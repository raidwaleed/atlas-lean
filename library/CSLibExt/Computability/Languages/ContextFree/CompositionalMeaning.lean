/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.CompositionalFragment
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Denotational

/-!
# Meanings of the two fragment parses

The lexical environment interprets `everybody` and `someone` as the
person-restricted universal and existential quantifiers and
`admires` as the given relation. The surface parse means
every person admires some person; the inverse parse means some
person is admired by every person; every valid sentence tree means
exactly the formula of its own parse.
-/

@[expose] public section

namespace Cslib.Language.CompositionalFragment

open Cslib.Languages.LambdaCalculus.Stlc
open scoped CslibStlc

/-- **Interpretation of the base types of the fragment.**
The fragment is a small context-free grammar for sentences such as "everybody admires someone",
whose parse trees are compiled into terms of a simply typed lambda calculus over two base types,
entities $e$ and truth values $t$. A model consists of a set $D$ of entities, a predicate "person"
on $D$ and a binary relation "admire" on $D$. For a set $D$, the base types are interpreted by
sending the entity type $e$ to $D$ and the truth-value type $t$ to the type of propositions. -/
def ID (D : Type) : Bool → Type := fun b => if b then Prop else D

/-- **The empty environment.**
The fragment is a small context-free grammar for sentences such as "everybody admires someone",
whose parse trees are compiled into terms of a simply typed lambda calculus over two base types,
entities $e$ and truth values $t$. A model consists of a set $D$ of entities, a predicate "person"
on $D$ and a binary relation "admire" on $D$. An environment for a typing context assigns to each
variable of the context a value of its type. For the empty context there are no variables, and the
environment for it is the unique, empty assignment. -/
def envNil (I : Bool → Type) : Env I [] := fun x => nomatch x

/-- **Meaning of the quantifier everybody.**
The fragment is a small context-free grammar for sentences such as "everybody admires someone",
whose parse trees are compiled into terms of a simply typed lambda calculus over two base types,
entities $e$ and truth values $t$. A model consists of a set $D$ of entities, a predicate "person"
on $D$ and a binary relation "admire" on $D$. In a model, the word "everybody" denotes the
generalized quantifier of type $(e \to t) \to t$ sending a property $P$ of entities to the
proposition that $P(x)$ holds for every entity $x$ that is a person. -/
def everybodyDen (D : Type) (person : D → Prop) : Ty.denote (ID D) QTy :=
  fun P => ∀ x : D, person x → P x

/-- **Meaning of the quantifier someone.**
The fragment is a small context-free grammar for sentences such as "everybody admires someone",
whose parse trees are compiled into terms of a simply typed lambda calculus over two base types,
entities $e$ and truth values $t$. A model consists of a set $D$ of entities, a predicate "person"
on $D$ and a binary relation "admire" on $D$. In a model, the word "someone" denotes the generalized
quantifier of type $(e \to t) \to t$ sending a property $P$ of entities to the proposition that some
entity $y$ is a person and satisfies $P(y)$. -/
def someoneDen (D : Type) (person : D → Prop) : Ty.denote (ID D) QTy :=
  fun P => ∃ y : D, person y ∧ P y

/-- **Meaning of the verb admires.**
The fragment is a small context-free grammar for sentences such as "everybody admires someone",
whose parse trees are compiled into terms of a simply typed lambda calculus over two base types,
entities $e$ and truth values $t$. A model consists of a set $D$ of entities, a predicate "person"
on $D$ and a binary relation "admire" on $D$. In a model, the word "admires" denotes the function of
type $e \to e \to t$ sending entities $x$ and $y$ to the proposition that $x$ admires $y$. -/
def admiresDen (D : Type) (admire : D → D → Prop) : Ty.denote (ID D) RTy :=
  fun x y => admire x y

/-- **The lexical environment of the fragment.**
The fragment is a small context-free grammar for sentences such as "everybody admires someone",
whose parse trees are compiled into terms of a simply typed lambda calculus over two base types,
entities $e$ and truth values $t$. A model consists of a set $D$ of entities, a predicate "person"
on $D$ and a binary relation "admire" on $D$. The lexical context has three slots, two of quantifier
type $(e \to t) \to t$ and one of relation type $e \to e \to t$. In a model, the lexical environment
assigns to slot $0$ the meaning of "everybody", to slot $1$ the meaning of "someone", and to slot
$2$ the meaning of "admires". -/
def lexEnv (D : Type) (person : D → Prop) (admire : D → D → Prop) :
    Env (ID D) LexCtx :=
  Env.cons (everybodyDen D person)
    (Env.cons (someoneDen D person)
      (Env.cons (admiresDen D admire) (envNil (ID D))))

/-- **Meaning of a sentence parse.**
The fragment is a small context-free grammar for sentences such as "everybody admires someone",
whose parse trees are compiled into terms of a simply typed lambda calculus over two base types,
entities $e$ and truth values $t$. A model consists of a set $D$ of entities, a predicate "person"
on $D$ and a binary relation "admire" on $D$. For a parse tree that is valid for the grammar and
whose root is the sentence category, its meaning in a model is the proposition obtained by compiling
the tree to a closed term of type $t$ over the lexical context and interpreting that term, in the
standard semantics of the simply typed lambda calculus, in the lexical environment of the model. -/
def meaning (D : Type) (person : D → Prop) (admire : D → D → Prop)
    (tr : PDerivTree Cat Token) (h : IsValidTree Token g tr)
    (hr : tr.rootOf = catS) : Prop :=
  Tm.denote (ID D) (compileAt catS tr hr h) (lexEnv D person admire)

/-- **Meanings of the surface and inverse scope parses.**
In the fragment for \"everybody admires someone\", interpret \"everybody\" and \"someone\" as
quantifiers restricted to a predicate $\mathrm{person}$ on a domain $D$ and \"admires\" as a
relation $\mathrm{admire}$. The surface parse means $\forall x\,(\mathrm{person}(x) \to \exists
y\,(\mathrm{person}(y) \wedge \mathrm{admire}(x, y)))$, the inverse parse means $\exists
y\,(\mathrm{person}(y) \wedge \forall x\,(\mathrm{person}(x) \to \mathrm{admire}(x, y)))$, and for
every valid sentence tree, its meaning holds exactly when either the tree is the surface parse and
the first formula holds, or the tree is the inverse parse and the second formula holds. -/
theorem surface_inverse_meanings (D : Type) (person : D → Prop)
    (admire : D → D → Prop) :
    (meaning D person admire surfaceTree surfaceTree_valid rfl ↔
      ∀ x : D, person x → ∃ y : D, person y ∧ admire x y) ∧
    (meaning D person admire inverseTree inverseTree_valid rfl ↔
      ∃ y : D, person y ∧ ∀ x : D, person x → admire x y) ∧
    (∀ (tr : PDerivTree Cat Token) (h : IsValidTree Token g tr)
        (hr : tr.rootOf = catS),
      meaning D person admire tr h hr ↔
        (tr = surfaceTree ∧ ∀ x : D, person x → ∃ y : D, person y ∧ admire x y) ∨
        (tr = inverseTree ∧ ∃ y : D, person y ∧ ∀ x : D, person x → admire x y)) := by
  have hSurfM : meaning D person admire surfaceTree surfaceTree_valid rfl ↔
      ∀ x : D, person x → ∃ y : D, person y ∧ admire x y := Iff.rfl
  have hInvM : meaning D person admire inverseTree inverseTree_valid rfl ↔
      ∃ y : D, person y ∧ ∀ x : D, person x → admire x y := Iff.rfl
  refine ⟨hSurfM, hInvM, fun tr h hr => ?_⟩
  obtain rfl | rfl := (valid_sentence_trees tr).mp ⟨h, hr⟩
  · rw [hSurfM]
    simp [surface_ne_inverse]
  · rw [hInvM]
    simp [surface_ne_inverse.symm]

end Cslib.Language.CompositionalFragment

