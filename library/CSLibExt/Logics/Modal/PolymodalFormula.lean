/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs

@[expose] public section

/-!
# Polymodal formulas with Thomason's primitives

For a type `I` of modality labels, the formulas are built from the propositional variables
`p₀, p₁, …` by negation, disjunction and one box `□ᵢ` for each label `i`. This file defines the
derived implication and possibility, uniform substitution, the classical propositional
tautologies of the language, the distribution axiom of each box, derivability from a set of extra
axioms by the rules of a normal modal logic, and finite axiomatizability.
`CSLibExt.Logics.Modal.NormalPolymodalLogic` defines normal modal logics in this language and shows
that the formulas derivable from a set of extra axioms form the least normal modal logic
containing them.

## References

* [S. K. Thomason, *Undecidability of the Completeness Problem of Modal Logic*
  (p. 341, signature, axioms, and rules)][thomason1982undecidability] (not read; unverified).
* [W. H. Holliday and T. Litak, *Complete Additivity and Modal Incompleteness*
  (§2, pp. 6–7, propositional variables, normality in each modality and closing a set of
  axioms)][holliday2019completev2] (not read; unverified).
-/

namespace Cslib.Modal.Polymodal

universe u

/-- **Polymodal formulas.** For a type $I$ of modality labels, the formulas are generated from the
propositional variables $p_0, p_1, \ldots$ by negation $\neg\varphi$, disjunction
$\varphi \lor \psi$ and, for each $i \in I$, the box $\Box_i \varphi$. These are Thomason's
primitives. Allowing an arbitrary type `I` of labels is introduced here; the page takes the
signature finite.

Source: [S. K. Thomason, *Undecidability of the Completeness Problem of Modal Logic*
(p. 341, signature, axioms, and rules)][thomason1982undecidability] (not read; unverified).

Source: [W. H. Holliday and T. Litak, *Complete Additivity and Modal Incompleteness*
(§2, pp. 6–7, propositional variables, normality in each modality and closing a set of
axioms)][holliday2019completev2] (not read; unverified). -/
inductive Formula (I : Type u) : Type u where
  /-- The propositional variable $p_n$. -/
  | var (n : ℕ) : Formula I
  /-- The negation $\neg\varphi$. -/
  | neg (φ : Formula I) : Formula I
  /-- The disjunction $\varphi \lor \psi$. -/
  | disj (φ ψ : Formula I) : Formula I
  /-- The box $\Box_i \varphi$ of the modality $i$. -/
  | box (i : I) (φ : Formula I) : Formula I

namespace Formula

variable {I : Type u}

/-- **Implication.** For polymodal formulas $\varphi$ and $\psi$, the implication
$\varphi \to \psi$ is the formula $\neg\varphi \lor \psi$. -/
def imp (φ ψ : Formula I) : Formula I :=
  .disj (.neg φ) ψ

/-- **Possibility.** For a modality $i$ and a polymodal formula $\varphi$, the possibility
$\Diamond_i \varphi$ is the formula $\neg\Box_i\neg\varphi$. -/
def diamond (i : I) (φ : Formula I) : Formula I :=
  .neg (.box i (.neg φ))

/-- **Uniform substitution.** For a polymodal formula $\varphi$ and formulas
$\sigma(0), \sigma(1), \ldots$, the formula $\varphi[\sigma]$ replaces every occurrence of each
propositional variable $p_n$ in $\varphi$ by $\sigma(n)$, all at once, and keeps the negations,
disjunctions and boxes. -/
def subst (σ : ℕ → Formula I) : Formula I → Formula I
  | var n => σ n
  | neg φ => neg (subst σ φ)
  | disj φ ψ => disj (subst σ φ) (subst σ ψ)
  | box i φ => box i (subst σ φ)

/-- **Boolean evaluation.** Given a truth value $v(\chi)$ for every polymodal formula $\chi$, a
formula is evaluated by the truth tables of negation and disjunction, while each propositional
variable $p_n$ and each boxed formula $\Box_i \chi$ takes the value $v$ gives it; identical
subformulas thus get the same value. -/
def booleanEval (v : Formula I → Prop) : Formula I → Prop
  | var n => v (var n)
  | neg φ => ¬booleanEval v φ
  | disj φ ψ => booleanEval v φ ∨ booleanEval v ψ
  | box i φ => v (box i φ)

/-- **Classical propositional tautologies.** A polymodal formula is a classical propositional
tautology if it is true under every Boolean evaluation `booleanEval v`, that is, for every
assignment of truth values to its propositional variables and its boxed subformulas, read as
propositional letters. -/
def IsTautology (φ : Formula I) : Prop :=
  ∀ v, booleanEval v φ

end Formula

open Formula

variable {I : Type u}

/-- **The distribution axiom.** For a modality $i$, the axiom $K_i$ is the polymodal formula
$\Box_i(p_0 \to p_1) \to (\Box_i p_0 \to \Box_i p_1)$ in the propositional variables $p_0$ and
$p_1$, where $\varphi \to \psi$ is $\neg\varphi \lor \psi$.

Source: [S. K. Thomason, *Undecidability of the Completeness Problem of Modal Logic*
(p. 341, signature, axioms, and rules)][thomason1982undecidability] (not read; unverified). -/
def axiomK (i : I) : Formula I :=
  .imp (.box i (.imp (.var 0) (.var 1))) (.imp (.box i (.var 0)) (.box i (.var 1)))

/-- **Derivability from extra axioms.** Let $\Lambda$ be a set of polymodal formulas over a type
$I$ of modality labels. The formulas derivable from $\Lambda$ are those obtained from the members
of $\Lambda$, the classical propositional tautologies (`Formula.IsTautology`) and the axioms
$\Box_i(p_0 \to p_1) \to (\Box_i p_0 \to \Box_i p_1)$ for $i \in I$ by modus ponens (from
$\varphi$ and $\varphi \to \psi$, infer $\psi$, where $\varphi \to \psi$ is
$\neg\varphi \lor \psi$), uniform substitution (from $\varphi$, infer $\varphi[\sigma]$ for any
formulas $\sigma(0), \sigma(1), \ldots$ replacing the variables $p_0, p_1, \ldots$) and
necessitation for each $i \in I$ (from $\varphi$, infer $\Box_i \varphi$). Substitution applies to
the members of $\Lambda$ as well.

Source: [S. K. Thomason, *Undecidability of the Completeness Problem of Modal Logic*
(p. 341, signature, axioms, and rules)][thomason1982undecidability] (not read; unverified).

Source: [W. H. Holliday and T. Litak, *Complete Additivity and Modal Incompleteness*
(§2, pp. 6–7, propositional variables, normality in each modality and closing a set of
axioms)][holliday2019completev2] (not read; unverified). -/
inductive Derivable (Λ : Set (Formula I)) : Formula I → Prop where
  /-- Each extra axiom is derivable. -/
  | extra {φ : Formula I} : φ ∈ Λ → Derivable Λ φ
  /-- Each classical propositional tautology is derivable. -/
  | tautology {φ : Formula I} : φ.IsTautology → Derivable Λ φ
  /-- The distribution axiom of each modality is derivable. -/
  | k (i : I) : Derivable Λ (axiomK i)
  /-- Modus ponens. -/
  | mp {φ ψ : Formula I} : Derivable Λ φ → Derivable Λ (φ.imp ψ) → Derivable Λ ψ
  /-- Uniform substitution. -/
  | subst (σ : ℕ → Formula I) {φ : Formula I} : Derivable Λ φ → Derivable Λ (φ.subst σ)
  /-- Necessitation for the modality `i`. -/
  | nec (i : I) {φ : Formula I} : Derivable Λ φ → Derivable Λ (.box i φ)

/-- **Finite axiomatizability.** A set $L$ of polymodal formulas over a type $I$ of modality labels
is finitely axiomatizable if there is a finite set $\Lambda$ of formulas such that $L$ is exactly
the set of formulas derivable from $\Lambda$ (`Derivable`), that is, the set obtained from the
members of $\Lambda$, the classical propositional tautologies and the axioms
$\Box_i(p_0 \to p_1) \to (\Box_i p_0 \to \Box_i p_1)$ by modus ponens, uniform substitution and
necessitation for each $i \in I$. -/
def IsFinitelyAxiomatizable (L : Set (Formula I)) : Prop :=
  ∃ Λ : Set (Formula I), Λ.Finite ∧ L = {φ | Derivable Λ φ}

end Cslib.Modal.Polymodal
