/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.SymbolicDynamics.SFTPresentation

/-!
# A machine with a group as its tape

This file defines machines whose tape is a group $G$, relative to a finite symmetric generating set
of $G$ that contains $1_G$: a machine reads the symbol under its head, writes a symbol, changes its
state and moves its head by a generator. It also defines the configurations of such a machine, the
next configuration after one step, the initial configuration on a finite input, when the machine
accepts an input, and the empty input.

## Conventions

* The generating set is given by `Γ : GeneratingAlphabet G S`: generator `s : S` is `Γ.val s`.
* A configuration `(x, h, q)` is an element of `Configuration G Q A`, that is `(G → A) × G × Q`.
* An input is a finite set `F : Finset G` with `p : F → A`; `M.step^[n]` is $n$ steps.
-/

public section

namespace Cslib.Decidability

open SymbolicDynamics.GroupSubshift

variable {G S : Type*} [Group G] [Finite S]

/-- **A machine with a group as its tape.** Let $G$ be a group with a finite generating set $S$ such
that $1_G \in S$ and $s^{-1} \in S$ for every $s \in S$. A $G$-machine relative to $S$ consists of a
finite state set $Q$, a finite tape alphabet $\Sigma$, a blank symbol $\sqcup \in \Sigma$, an
initial state $q_0 \in Q$, a set of accepting states $Q_F \subseteq Q$, and a total transition
function $\delta \colon \Sigma \times Q \to \Sigma \times Q \times S$.

Here the generating set is a finite symmetric generating alphabet $\Gamma$, a family
$(\Gamma(s))_{s \in S}$ of elements of $G$ indexed by a finite type $S$ whose image generates $G$
and is closed under inverses, and the field `one_mem` says that $1_G$ is one of its elements. The
Lean form, with the generators given as such an indexed family, is introduced here.

Source: as defined on the repository page
`graph/roadmap/Geometry/geometric-group-theory/domino-problem-on-groups/group-tape-machine.md`,
which credits [N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for subshifts on
finitely generated groups*, Theoretical Computer Science 661 (2017), 35–55; numbering of
arXiv:1412.2582v3, Section 3, definition and input convention for G-machines, pp. 19–20;
moving-head convention as used in the proof of Theorem 3.7, p. 26][aubrun2017effectiveness]
(not read; unverified). -/
structure GroupTapeMachine (Γ : GeneratingAlphabet G S) (Q A : Type*) [Finite Q] [Finite A] where
  /-- The identity of the group is one of the generators. -/
  one_mem : (1 : G) ∈ Set.range Γ.val
  /-- The blank symbol. -/
  blank : A
  /-- The initial state. -/
  start : Q
  /-- The set of accepting states. -/
  accept : Set Q
  /-- The transition function: from the scanned symbol and the state, the symbol written, the
  next state and the generator by which the head moves. -/
  δ : A → Q → A × Q × S

namespace GroupTapeMachine

variable {Γ : GeneratingAlphabet G S} {Q A : Type*} [Finite Q] [Finite A]
  (M : GroupTapeMachine Γ Q A)

/-- **Configurations of a machine with a group as its tape.** A configuration is a triple
$(x, h, q)$ of a tape $x \colon G \to \Sigma$, a head position $h \in G$ and a state $q \in Q$.

Source: as defined on the repository page
`graph/roadmap/Geometry/geometric-group-theory/domino-problem-on-groups/group-tape-machine.md`,
which credits [N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for subshifts on
finitely generated groups*, Theoretical Computer Science 661 (2017), 35–55; numbering of
arXiv:1412.2582v3, Section 3, definition and input convention for G-machines, pp. 19–20;
moving-head convention as used in the proof of Theorem 3.7, p. 26][aubrun2017effectiveness]
(not read; unverified). -/
abbrev Configuration (G Q A : Type*) : Type _ := (G → A) × G × Q

open Classical in
/-- **The next configuration of a machine with a group as its tape.** If
$\delta(x(h), q) = (b, r, s)$, the next configuration after the configuration $(x, h, q)$ has the
tape equal to $x$ except that cell $h$ now contains $b$, the head position $h \, \Gamma(s)$ and the
state $r$.

Source: as defined on the repository page
`graph/roadmap/Geometry/geometric-group-theory/domino-problem-on-groups/group-tape-machine.md`,
which credits [N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for subshifts on
finitely generated groups*, Theoretical Computer Science 661 (2017), 35–55; numbering of
arXiv:1412.2582v3, Section 3, definition and input convention for G-machines, pp. 19–20;
moving-head convention as used in the proof of Theorem 3.7, p. 26][aubrun2017effectiveness]
(not read; unverified). -/
@[expose] noncomputable def step (c : Configuration G Q A) : Configuration G Q A :=
  (Function.update c.1 c.2.1 (M.δ (c.1 c.2.1) c.2.2).1,
    c.2.1 * Γ.val (M.δ (c.1 c.2.1) c.2.2).2.2, (M.δ (c.1 c.2.1) c.2.2).2.1)

open Classical in
/-- **The initial configuration of a machine with a group as its tape.** On the input
$p \colon F \to \Sigma$ for a finite set $F \subseteq G$, the initial configuration has the tape
containing $p$ on $F$ and the blank symbol elsewhere, the head at $1_G$ and the initial state
$q_0$.

Source: as defined on the repository page
`graph/roadmap/Geometry/geometric-group-theory/domino-problem-on-groups/group-tape-machine.md`,
which credits [N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for subshifts on
finitely generated groups*, Theoretical Computer Science 661 (2017), 35–55; numbering of
arXiv:1412.2582v3, Section 3, definition and input convention for G-machines, pp. 19–20;
moving-head convention as used in the proof of Theorem 3.7, p. 26][aubrun2017effectiveness]
(not read; unverified). -/
@[expose] noncomputable def initial (F : Finset G) (p : F → A) : Configuration G Q A :=
  (fun g => if h : g ∈ F then p ⟨g, h⟩ else M.blank, 1, M.start)

/-- **Acceptance by a machine with a group as its tape.** The machine accepts the input
$p \colon F \to \Sigma$ if its state belongs to the set $Q_F$ of accepting states after some
number $n \ge 0$ of steps from the initial configuration on $p$.

Source: as defined on the repository page
`graph/roadmap/Geometry/geometric-group-theory/domino-problem-on-groups/group-tape-machine.md`,
which credits [N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for subshifts on
finitely generated groups*, Theoretical Computer Science 661 (2017), 35–55; numbering of
arXiv:1412.2582v3, Section 3, definition and input convention for G-machines, pp. 19–20;
moving-head convention as used in the proof of Theorem 3.7, p. 26][aubrun2017effectiveness]
(not read; unverified). -/
@[expose] def Accepts (F : Finset G) (p : F → A) : Prop :=
  ∃ n : ℕ, (M.step^[n] (M.initial F p)).2.2 ∈ M.accept

/-- **The empty input of a machine with a group as its tape.** The empty input is the input
$p \colon F \to \Sigma$ with $F = \varnothing$.

Source: as defined on the repository page
`graph/roadmap/Geometry/geometric-group-theory/domino-problem-on-groups/group-tape-machine.md`,
which credits [N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for subshifts on
finitely generated groups*, Theoretical Computer Science 661 (2017), 35–55; numbering of
arXiv:1412.2582v3, Section 3, definition and input convention for G-machines, pp. 19–20;
moving-head convention as used in the proof of Theorem 3.7, p. 26][aubrun2017effectiveness]
(not read; unverified). -/
def emptyInput {G A : Type*} : (∅ : Finset G) → A :=
  fun x => absurd x.2 (Finset.notMem_empty x.1)

end GroupTapeMachine

end Cslib.Decidability
