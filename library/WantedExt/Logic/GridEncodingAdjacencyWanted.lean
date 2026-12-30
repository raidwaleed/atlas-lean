/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted

public section

namespace WantedExt.Logic.GridEncodingAdjacencyWanted

universe u

/-- **Horizontal and vertical adjacency in a grid encoding.** Given a nonempty domain $A$,
a ternary relation $R \subseteq A^3$, and a unary relation $E \subseteq A$, define the
relations of $\mathcal A^* = (A,H,V)$ as follows. For $a,b \in A$, let $P(a,b)$ mean
that some $c \in A$ satisfies $(R(a,b,c) \lor R(c,a,b))$. Then $H(a,b)$ holds exactly
when $P(a,b)$ holds and both or neither of $a,b$ belong to $E$. Likewise, $V(a,b)$ holds
exactly when $P(a,b)$ holds and exactly one of $a,b$ belongs to $E$. The elements
$a,b,c$ need not be distinct. The nonempty-domain hypothesis keeps the page's convention for
structures; the construction does not use it, since both relations are defined over every domain
$A$, including the empty one.

Source: E. Kieroński and A. Kuusisto, “Complexity and Expressivity of Uniform
One-Dimensional Fragment with Equality,” MFCS 2014, Part I, LNCS 8634, §5, p. 15,
doi:10.1007/978-3-662-44522-8_31. -/
def_wanted gridEncodingAdjacency {A : Type u} [_hA : Nonempty A]
    (R : A → A → A → Prop) (E : A → Prop) :
    { p : (A → A → Prop) × (A → A → Prop) //
      ∀ a b : A,
        (p.1 a b ↔
          (∃ c : A, R a b c ∨ R c a b) ∧
          ((E a ∧ E b) ∨ (¬ E a ∧ ¬ E b))) ∧
        (p.2 a b ↔
          (∃ c : A, R a b c ∨ R c a b) ∧
          ((E a ∧ ¬ E b) ∨ (¬ E a ∧ E b))) }

end WantedExt.Logic.GridEncodingAdjacencyWanted
