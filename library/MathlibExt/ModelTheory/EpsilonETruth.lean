/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Semantics
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# εE-truth in a structure with a probability measure

This file defines εE-truth of first-order formulas in a structure whose universe carries a
probability measure: an existential quantifier keeps its usual meaning, while a universal
quantifier asks for a measurable satisfying set of measure at least $1 - \varepsilon$.

## Main definitions

* `WantedExt.Logic.EpsilonETruthWanted.epsilonETruth`: the relation, together with a proof that it
  satisfies the clauses listed in its docstring.

## Implementation notes

The truth of a negation is not the negation of truth: a universal formula and its negation can
both be true. So a recursion on formulas computes two propositions together, the truth of a formula
and the truth of its negation, and the relation is the first of them. Mathlib builds formulas from
falsity, equalities, relation symbols, implications and universal quantifiers, and defines the
other connectives and the existential quantifier from these. Their clauses are proved by unfolding
those definitions.

That the signature is countable and that the measure has total mass one belong to the setting; like
the bounds on $\varepsilon$, neither the clauses nor the construction use them.
-/

@[expose] public section

namespace WantedExt.Logic.EpsilonETruthWanted

open FirstOrder FirstOrder.Language MeasureTheory

universe u v w z

/-- **εE-truth in a probability structure.** For a first-order language $\mathcal L$ with
countable signature, an $\mathcal L$-structure $\mathcal M$ on a measurable space $M$,
a probability measure $\mathcal D$ on $M$, and $0 \leq \epsilon \leq 1$, the relation
$(\mathcal M,\mathcal D) \models_\epsilon \phi$ is specified for formulas with assignments
of their free and currently bound variables to elements of $M$. The bounds $0 \le \varepsilon \le 1$
are the source's setting; the specification does not use them.

Falsity is false and its negation is true. Atoms have ordinary first-order truth values.
Conjunction and disjunction mean “and” and “or”; $\exists x\,\phi$ means that some
$a \in M$ satisfies $\phi(a)$; and $\forall x\,\phi$ means that its satisfying set is
measurable and has
$\mathcal D$-measure at least $1-\epsilon$.

Atomic negation complements atomic truth. Compound negation obeys De Morgan's laws,
double-negation elimination, and the dualities $\neg\exists x\,\phi = \forall x\,\neg\phi$
and $\neg\forall x\,\phi = \exists x\,\neg\phi$. Implication is evaluated as
$\neg\phi \vee \psi$, its negation as $\phi \wedge \neg\psi$, and equivalence as
$(\phi \to \psi) \wedge (\psi \to \phi)$.

Source: G. Yang, *Computabilities of validity and satisfiability in probability logics
over finite and countable models*, arXiv:1410.3059v2, Section 1.1.2, p. 5, and
Definition 2.1.1, pp. 6–7, https://arxiv.org/abs/1410.3059v2. -/
def epsilonETruth (L : Language.{u, v}) [Countable L.Symbols]
    (M : Type w) [L.Structure M] [MeasurableSpace M]
    (D : Measure M) [IsProbabilityMeasure D]
    (ε : ℝ) (_hε₀ : 0 ≤ ε) (_hε₁ : ε ≤ 1) (α : Type z) :
    { truth : ∀ n : ℕ, L.BoundedFormula α n → (α → M) → (Fin n → M) → Prop //
      ∀ (n : ℕ) (v : α → M) (xs : Fin n → M),
        (truth n .falsum v xs ↔ False) ∧
        (truth n (.falsum : L.BoundedFormula α n).not v xs ↔ True) ∧
        (∀ φ : L.BoundedFormula α n, φ.IsAtomic →
          (truth n φ v xs ↔ φ.Realize v xs)) ∧
        (∀ φ ψ : L.BoundedFormula α n,
          (truth n (φ ⊓ ψ) v xs ↔ truth n φ v xs ∧ truth n ψ v xs) ∧
          (truth n (φ ⊔ ψ) v xs ↔ truth n φ v xs ∨ truth n ψ v xs)) ∧
        (∀ φ : L.BoundedFormula α (n + 1),
          truth n φ.ex v xs ↔ ∃ a : M, truth (n + 1) φ v (Fin.snoc xs a)) ∧
        (∀ φ : L.BoundedFormula α (n + 1),
          truth n φ.all v xs ↔
            MeasurableSet {a : M | truth (n + 1) φ v (Fin.snoc xs a)} ∧
            ENNReal.ofReal (1 - ε) ≤ D {a : M | truth (n + 1) φ v (Fin.snoc xs a)}) ∧
        (∀ φ : L.BoundedFormula α n, φ.IsAtomic →
          (truth n φ.not v xs ↔ ¬ truth n φ v xs)) ∧
        (∀ φ ψ : L.BoundedFormula α n,
          (truth n (φ ⊓ ψ).not v xs ↔ truth n (φ.not ⊔ ψ.not) v xs) ∧
          (truth n (φ ⊔ ψ).not v xs ↔ truth n (φ.not ⊓ ψ.not) v xs)) ∧
        (∀ φ : L.BoundedFormula α n,
          truth n φ.not.not v xs ↔ truth n φ v xs) ∧
        (∀ φ : L.BoundedFormula α (n + 1),
          (truth n φ.ex.not v xs ↔ truth n φ.not.all v xs) ∧
          (truth n φ.all.not v xs ↔ truth n φ.not.ex v xs)) ∧
        (∀ φ ψ : L.BoundedFormula α n,
          (truth n (φ.imp ψ) v xs ↔ truth n φ.not v xs ∨ truth n ψ v xs) ∧
          (truth n (φ.imp ψ).not v xs ↔ truth n (φ ⊓ ψ.not) v xs) ∧
          (truth n (φ.iff ψ) v xs ↔ truth n (φ.imp ψ ⊓ ψ.imp φ) v xs)) } :=
  ⟨fun _ φ v xs =>
    -- The pair consists of the truth of the formula and the truth of its negation.
    (BoundedFormula.rec
      (motive := fun n _ => (α → M) → (Fin n → M) → Prop × Prop)
      (falsum := fun _ _ => (False, True))
      (equal := fun s t v xs =>
        ((s.bdEqual t).Realize v xs, ¬ (s.bdEqual t).Realize v xs))
      (rel := fun R ts v xs =>
        ((R.boundedFormula ts).Realize v xs, ¬ (R.boundedFormula ts).Realize v xs))
      (imp := fun _ _ truth₁ truth₂ v xs =>
        ((truth₁ v xs).2 ∨ (truth₂ v xs).1, (truth₁ v xs).1 ∧ (truth₂ v xs).2))
      (all := fun _ truth v xs =>
        (MeasurableSet {a : M | (truth v (Fin.snoc xs a)).1} ∧
            ENNReal.ofReal (1 - ε) ≤ D {a : M | (truth v (Fin.snoc xs a)).1},
          ∃ a : M, (truth v (Fin.snoc xs a)).2))
      φ v xs).1, by
    intro n v xs
    -- A negation is an implication to falsity, so the pair of `φ.not` is the pair of `φ` swapped,
    -- up to `∨ False` and `∧ True`. The other connectives are built from it.
    have or_bot (p : Prop) : p ∨ False ↔ p := iff_of_eq (or_false p)
    have and_top (p : Prop) : p ∧ True ↔ p := iff_of_eq (and_true p)
    have double_not (p : Prop) : (p ∨ False) ∧ True ↔ p := (and_top _).trans (or_bot p)
    refine ⟨Iff.rfl, or_bot _, ?_, fun φ ψ => ⟨?_, ?_⟩, fun φ => ?_, fun φ => Iff.rfl, ?_,
      fun φ ψ => ⟨?_, ?_⟩, fun φ => ?_, fun φ => ⟨?_, ?_⟩, fun φ ψ => ⟨?_, ?_, Iff.rfl⟩⟩
    · rintro _ (_ | _) <;> exact Iff.rfl
    · exact (or_bot _).trans (and_congr_right' (and_top _))
    · exact or_congr_left (and_top _)
    · exact (or_bot _).trans (exists_congr fun _ => and_top _)
    · rintro _ (_ | _) <;> exact or_bot _
    · exact (or_bot _).trans ((and_top _).trans (or_congr_left (double_not _).symm))
    · exact or_congr_left (and_congr_right' (double_not _).symm)
    · exact (or_bot _).trans (and_top _)
    · exact (or_bot _).trans (and_top _)
    · exact or_congr_left (exists_congr fun _ => (double_not _).symm)
    · exact or_congr_left (or_bot _).symm
    · exact or_congr_left (and_congr_right' (double_not _).symm)⟩

end WantedExt.Logic.EpsilonETruthWanted
