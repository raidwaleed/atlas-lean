/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.PolymodalFormula
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-!
# Normal polymodal logics

A normal modal logic over a type `I` of modality labels is a set of polymodal formulas
(`CSLibExt.Logics.Modal.PolymodalFormula`) that contains the classical propositional tautologies
and the distribution axiom of each box, and is closed under modus ponens, uniform substitution and
necessitation for each box. The normal extension `K_I ⊕ Λ` (`normalExtension`) of a set `Λ` of
extra axioms, the set of formulas derivable from `Λ`, is the least normal modal logic containing
`Λ`; for `Λ` empty it is the minimal normal modal logic `K_I` (`minimalNormalLogic`). The
inconsistent logic (`inconsistentLogic`), the set of all formulas, is a normal modal logic as
well.

## References

* [S. K. Thomason, *Undecidability of the Completeness Problem of Modal Logic*
  (p. 341, signature, axioms, and rules)][thomason1982undecidability] (not read; unverified).
* [W. H. Holliday and T. Litak, *Complete Additivity and Modal Incompleteness*
  (§2, pp. 6–7, propositional variables, normality in each modality and closing a set of
  axioms)][holliday2019completev2] (not read; unverified).
-/

namespace Cslib.Modal.Polymodal

universe u

variable {I : Type u}

/-- **Normal polymodal logic.** Let $I$ be a type of modality labels.
Polymodal formulas are generated from the
propositional variables $p_0, p_1, \ldots$ by negation, disjunction and the boxes $\Box_i$ for
$i \in I$, and $\varphi \to \psi$ stands for $\neg\varphi \lor \psi$. A set $L$ of such formulas
is a *normal modal logic* if

* $L$ contains every classical propositional tautology, that is, every formula true under each
  assignment of truth values to its propositional variables and its boxed subformulas;
* $L$ contains, for each $i \in I$, the axiom $\Box_i(p_0 \to p_1) \to (\Box_i p_0 \to \Box_i p_1)$;
* $L$ is closed under modus ponens: if $\varphi \in L$ and $\varphi \to \psi \in L$, then
  $\psi \in L$;
* $L$ is closed under uniform substitution: if $\varphi \in L$, then $L$ contains the formula
  obtained from $\varphi$ by replacing each propositional variable $p_n$ by a formula
  $\sigma(n)$, for any formulas $\sigma(0), \sigma(1), \ldots$;
* $L$ is closed under necessitation for each $i \in I$: if $\varphi \in L$, then
  $\Box_i \varphi \in L$.

Source: [S. K. Thomason, *Undecidability of the Completeness Problem of Modal Logic*
(p. 341, signature, axioms, and rules)][thomason1982undecidability] (not read; unverified).

Source: [W. H. Holliday and T. Litak, *Complete Additivity and Modal Incompleteness*
(§2, pp. 6–7, propositional variables, normality in each modality and closing a set of
axioms)][holliday2019completev2] (not read; unverified). -/
def IsNormalLogic (L : Set (Formula I)) : Prop :=
  (∀ φ : Formula I, φ.IsTautology → φ ∈ L) ∧ (∀ i : I, axiomK i ∈ L) ∧
    (∀ φ ψ : Formula I, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L) ∧
    (∀ (σ : ℕ → Formula I) (φ : Formula I), φ ∈ L → φ.subst σ ∈ L) ∧
    ∀ (i : I) (φ : Formula I), φ ∈ L → Formula.box i φ ∈ L

/-- **Normal extension by extra axioms.** For a set $\Lambda$ of polymodal formulas over a type $I$
of modality labels, the normal extension $\mathbf K_I \oplus \Lambda$ is the set of formulas
derivable from $\Lambda$ (`Derivable`): those obtained from the members of $\Lambda$, the
classical propositional tautologies and the axioms
$\Box_i(p_0 \to p_1) \to (\Box_i p_0 \to \Box_i p_1)$ for $i \in I$ by modus ponens, uniform
substitution and necessitation for each $i \in I$.

Source: [S. K. Thomason, *Undecidability of the Completeness Problem of Modal Logic*
(p. 341, signature, axioms, and rules)][thomason1982undecidability] (not read; unverified).

Source: [W. H. Holliday and T. Litak, *Complete Additivity and Modal Incompleteness*
(§2, pp. 6–7, propositional variables, normality in each modality and closing a set of
axioms)][holliday2019completev2] (not read; unverified). -/
def normalExtension (Λ : Set (Formula I)) : Set (Formula I) :=
  {φ | Derivable Λ φ}

variable (I) in
/-- **The minimal normal modal logic.** For a type $I$ of modality labels, $\mathbf K_I$ is the
normal extension of the empty set of extra axioms (`normalExtension`): the set of formulas
obtained from the classical propositional tautologies and the axioms
$\Box_i(p_0 \to p_1) \to (\Box_i p_0 \to \Box_i p_1)$ for $i \in I$ by modus ponens, uniform
substitution and necessitation for each $i \in I$.

Source: [S. K. Thomason, *Undecidability of the Completeness Problem of Modal Logic*
(p. 341, signature, axioms, and rules)][thomason1982undecidability] (not read; unverified).

Source: [W. H. Holliday and T. Litak, *Complete Additivity and Modal Incompleteness*
(§2, pp. 6–7, propositional variables, normality in each modality and closing a set of
axioms)][holliday2019completev2] (not read; unverified). -/
def minimalNormalLogic : Set (Formula I) :=
  normalExtension ∅

variable (I) in
/-- **The inconsistent logic.** For a type $I$ of modality labels, the inconsistent logic is the
set of all polymodal formulas over $I$.

Source: [S. K. Thomason, *Undecidability of the Completeness Problem of Modal Logic*
(p. 344, use of the inconsistent logic)][thomason1982undecidability] (not read; unverified). -/
def inconsistentLogic : Set (Formula I) :=
  Set.univ

/-- **The least normal logic containing a set of axioms.** For a set $\Lambda$ of polymodal
formulas over a type $I$ of modality labels, the normal extension $\mathbf K_I \oplus \Lambda$
(`normalExtension`), the set of formulas derivable from $\Lambda$, is a normal modal logic
containing $\Lambda$ (`IsNormalLogic`), and it is contained in every normal modal logic
containing $\Lambda$. For $\Lambda$ empty this is the minimal normal modal logic $\mathbf K_I$
(`minimalNormalLogic`). -/
theorem isLeast_derivable (Λ : Set (Formula I)) :
    IsLeast {L | IsNormalLogic L ∧ Λ ⊆ L} (normalExtension Λ) := by
  unfold normalExtension
  refine ⟨⟨⟨fun _ h ↦ .tautology h, fun i ↦ .k i, fun _ _ h₁ h₂ ↦ .mp h₁ h₂,
    fun σ _ h ↦ .subst σ h, fun i _ h ↦ .nec i h⟩, fun _ h ↦ .extra h⟩, ?_⟩
  rintro L ⟨⟨hT, hK, hMP, hS, hN⟩, hΛ⟩ φ h
  induction h with
  | extra h => exact hΛ h
  | tautology h => exact hT _ h
  | k i => exact hK i
  | mp _ _ ih₁ ih₂ => exact hMP _ _ ih₁ ih₂
  | subst σ _ ih => exact hS σ _ ih
  | nec i _ ih => exact hN i _ ih

/-- **The inconsistent logic is normal.** For a type $I$ of modality labels, the inconsistent
logic (`inconsistentLogic`), the set of all polymodal formulas, is a normal modal logic
(`IsNormalLogic`). -/
theorem isNormalLogic_univ : IsNormalLogic (inconsistentLogic I) :=
  ⟨fun _ _ ↦ trivial, fun _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial,
    fun _ _ _ ↦ trivial⟩

end Cslib.Modal.Polymodal
