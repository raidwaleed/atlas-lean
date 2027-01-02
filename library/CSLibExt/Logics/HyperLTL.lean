/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.HMu
public import CSLibExt.Logics.Hyperproperties
public import CSLibExt.Logics.LTL.OmegaWord

/-!
# HyperLTL

HyperLTL states properties of sets of traces. A formula is a prefix of quantifiers over traces in
front of a formula of linear temporal logic whose atomic propositions are indexed by trace
variables. A closed formula denotes a hyperproperty, and a Kripke structure satisfies it when the
set of its traces belongs to that hyperproperty.

## Main definitions

* `Formula`, `Formula.free`, `Sentence`: the formulas, their free trace variables, and the closed
  formulas. The quantifier-free formulas are the `LTL.Formula`s over the pairs `(a, π)` of a
  proposition `a` and a trace variable `π`.
* `Assignment`, `Assignment.suffix`: the partial assignments of traces to trace variables, and their
  suffixes.
* `Assignment.SatisfiesLTL`, `Satisfies`: satisfaction under an assignment, for the quantifier-free
  formulas and for all formulas.
* `Sentence.hyperproperty`: the hyperproperty that a closed formula denotes.
* `RootedKripkeStructure`, `RootedKripkeStructure.traces`: the Kripke structures with a single
  initial state and a total transition relation, and their traces.
* `RootedKripkeStructure.Satisfies`: satisfaction of a closed formula by such a structure.

## Main results

* `Assignment.satisfiesLTL_iff_word_satisfies`: a quantifier-free formula holds under an assignment
  exactly when it holds, as an LTL formula, on the ω-word of the indexed propositions.
* `satisfies_ofIndexed`: satisfaction agrees with `HMuWanted.hyperLTLSatisfies`, whose formulas
  refer to the traces by path indices.

## Implementation notes

The primitive connectives of `LTL.Formula` are truth, negation, conjunction, next and until;
disjunction is `LTL.Formula.or`.

An indexed proposition is false when its variable has no assigned trace. This matters only for
formulas with free variables: in a closed formula, a quantifier assigns a trace to every variable
that occurs.

`HMuWanted.hyperLTLSatisfies` differs in form. Its formulas refer to the quantified traces by
indices, every index has a trace, and the temporal operators advance a position on each trace; here
the variables have names, the assignment is partial, and the temporal operators take suffixes.
`HMuWanted.FiniteModel` and `TemporalTeam.RootedKripkeStructure` are the structures of
`RootedKripkeStructure` with finitely many states.

## References

* M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, *Temporal
  logics for hyperproperties*, Principles of Security and Trust (POST 2014), Lecture Notes in
  Computer Science 8414, Springer, 2014, pp. 265–284, extended version arXiv:1401.4492: Section 2
  (syntax, semantics and Kripke structures).
-/

@[expose] public section

namespace Cslib.HyperLTL

universe u v w

/-- The HyperLTL formulas over the propositions `Atom` and the trace variables `Var`: a prefix of
trace quantifiers in front of an LTL formula over the indexed propositions $a_\pi$. -/
inductive Formula (Atom : Type u) (Var : Type v) : Type (max u v) where
  /-- A quantifier-free formula: an LTL formula whose atoms are the indexed propositions $a_\pi$,
  written `(a, π)`. -/
  | ltl (φ : LTL.Formula (Atom × Var))
  /-- The formula $\exists \pi.\ \psi$. -/
  | ex (π : Var) (ψ : Formula Atom Var)
  /-- The formula $\forall \pi.\ \psi$. -/
  | all (π : Var) (ψ : Formula Atom Var)

variable {Atom : Type u} {Var : Type v} {State : Type w}

/-- The trace variables that occur in a quantifier-free formula. -/
def ltlVars : LTL.Formula (Atom × Var) → Set Var
  | .atom (_, π) => {π}
  | .top => ∅
  | .not φ | .next φ => ltlVars φ
  | .and φ₁ φ₂ | .until φ₁ φ₂ => ltlVars φ₁ ∪ ltlVars φ₂

/-- The free trace variables of a formula: those that occur in its quantifier-free part and that no
quantifier binds. -/
def Formula.free : Formula Atom Var → Set Var
  | .ltl φ => ltlVars φ
  | .ex π ψ | .all π ψ => ψ.free \ {π}

/-- The closed formulas: those without free trace variables. -/
abbrev Sentence (Atom : Type u) (Var : Type v) := {ψ : Formula Atom Var // ψ.free = ∅}

/-- A partial assignment $\Pi$ of traces to trace variables. A variable with the value `none` has no
assigned trace. -/
abbrev Assignment (Atom : Type u) (Var : Type v) := Var → Option (ωSequence (Set Atom))

/-- The assignment $\Pi[i, \infty]$, which takes the suffix from position $i$ of every assigned
trace. -/
def Assignment.suffix (Γ : Assignment Atom Var) (i : ℕ) : Assignment Atom Var :=
  fun π => (Γ π).map (ωSequence.drop i)

/-- Satisfaction of a quantifier-free formula under a partial assignment $\Pi$. The formula $a_\pi$
holds if $\Pi(\pi)$ is defined and $a \in \Pi(\pi)[0]$. The formula $\mathbf X \varphi$ holds if
$\varphi$ holds under $\Pi[1, \infty]$, and $\varphi_1\ \mathbf U\ \varphi_2$ holds if, for some
$i$, $\varphi_2$ holds under $\Pi[i, \infty]$ and $\varphi_1$ holds under $\Pi[j, \infty]$ for all
$j < i$. The Boolean connectives have their usual meaning. -/
def Assignment.SatisfiesLTL (Γ : Assignment Atom Var) : LTL.Formula (Atom × Var) → Prop
  | .atom (a, π) => ∃ t ∈ Γ π, a ∈ t 0
  | .top => True
  | .not φ => ¬ Γ.SatisfiesLTL φ
  | .and φ₁ φ₂ => Γ.SatisfiesLTL φ₁ ∧ Γ.SatisfiesLTL φ₂
  | .next φ => (Γ.suffix 1).SatisfiesLTL φ
  | .until φ₁ φ₂ =>
    ∃ i, (Γ.suffix i).SatisfiesLTL φ₂ ∧ ∀ j < i, (Γ.suffix j).SatisfiesLTL φ₁

/-- Satisfaction $\Pi \models_T \psi$ of a formula, for a set $T$ of traces and a partial assignment
$\Pi$. The formula $\exists \pi.\ \psi$ holds if $\psi$ holds under $\Pi[\pi \mapsto t]$ for some
$t \in T$, and $\forall \pi.\ \psi$ if $\psi$ holds under $\Pi[\pi \mapsto t]$ for all $t \in T$. -/
def Satisfies [DecidableEq Var] (T : ωLanguage (Set Atom)) :
    Assignment Atom Var → Formula Atom Var → Prop
  | Γ, .ltl φ => Γ.SatisfiesLTL φ
  | Γ, .ex π ψ => ∃ t ∈ T, Satisfies T (Function.update Γ π (some t)) ψ
  | Γ, .all π ψ => ∀ t ∈ T, Satisfies T (Function.update Γ π (some t)) ψ

/-- The hyperproperty that a closed formula denotes: the set of all sets $T$ of traces that satisfy
it, that is, for which the empty assignment satisfies it. -/
def Sentence.hyperproperty [DecidableEq Var] (ψ : Sentence Atom Var) :
    Temporal.Hyperproperty (Set Atom) :=
  {T | Satisfies T (fun _ => none) ψ.1}

/-- A Kripke structure $K = (S, s_0, \delta, AP, L)$ with the single initial state $s_0$ and a total
transition relation $s' \in \delta(s)$. The set $S$ of states may be infinite. -/
structure RootedKripkeStructure (State : Type w) (Atom : Type u)
    extends KripkeStructure State Atom where
  /-- The initial state $s_0$. -/
  root : State
  /-- The set of initial states is $\{s_0\}$. -/
  initial_eq : initial = {root}
  /-- Every state has at least one successor. -/
  serial : CTL.Serial lts

/-- The set $\mathrm{Traces}(K)$ of the label sequences $L(s_0) L(s_1) L(s_2) \cdots$ of the
infinite paths $s_0 s_1 s_2 \cdots$ of $K$ from its initial state. -/
def RootedKripkeStructure.traces (K : RootedKripkeStructure State Atom) : ωLanguage (Set Atom) :=
  {t : ωSequence (Set Atom) | ∃ s : ℕ → State,
    s 0 = K.root ∧ K.lts.OmegaRun s ∧ ∀ i, t i = {a | K.label (s i) a}}

/-- **HyperLTL.** Satisfaction of a closed HyperLTL formula by a Kripke structure, defined as
follows. A *trace* over a set $AP$ of atomic propositions is an infinite sequence
$t \in (2^{AP})^\omega$. The *HyperLTL* formulas, over an infinite set of trace variables $\pi$, are

$$\psi ::= \exists \pi.\ \psi \mid \forall \pi.\ \psi \mid \varphi, \qquad
\varphi ::= a_\pi \mid \neg\varphi \mid \varphi \vee \varphi \mid \mathbf X\varphi \mid
\varphi\ \mathbf U\ \varphi,$$

that is, linear temporal logic with each atomic proposition indexed by a trace variable, and a
prefix of trace quantifiers. For a set $T$ of traces and a partial assignment $\Pi$ of traces to
variables:

* $\Pi \models_T \exists\pi.\ \psi$ iff $\Pi[\pi \mapsto t] \models_T \psi$ for some $t \in T$, and
  $\Pi \models_T \forall\pi.\ \psi$ iff $\Pi[\pi \mapsto t] \models_T \psi$ for all $t \in T$;
* $\Pi \models_T a_\pi$ iff $\Pi(\pi)$ is defined and $a \in \Pi(\pi)[0]$, and $\neg$ and $\vee$
  have their usual meaning;
* $\Pi \models_T \mathbf X\varphi$ iff $\Pi[1, \infty] \models_T \varphi$;
* $\Pi \models_T \varphi_1\ \mathbf U\ \varphi_2$ iff some $i \ge 0$ has
  $\Pi[i, \infty] \models_T \varphi_2$ and $\Pi[j, \infty] \models_T \varphi_1$ for all $j < i$,

where $\Pi[i, \infty]$ takes the suffix from position $i$ of every assigned trace. The set $T$
satisfies a closed formula $\psi$ if the empty assignment does, so $\psi$ denotes a hyperproperty:
the set of all sets of traces that satisfy it.

A Kripke structure $K = (S, s_0, \delta, AP, L)$, with the single initial state $s_0$ and a total
transition relation $s' \in \delta(s)$, *satisfies* a closed formula $\psi$ if its set of traces
does. The traces of $K$ are the label sequences $L(s_0) L(s_1) L(s_2) \cdots$ of the infinite paths
$s_0 s_1 s_2 \cdots$ from the initial state, with $s_{i+1} \in \delta(s_i)$ for all $i$.

The quantifier-free formulas are all formulas of linear temporal logic over the indexed
propositions, so $\top$ and $\wedge$ are connectives too, and $\varphi_1 \vee \varphi_2$ stands for
$\neg(\neg\varphi_1 \wedge \neg\varphi_2)$. That there are infinitely many trace variables is an
assumption of the logic, which the definition of satisfaction does not use.

Source: M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez,
*Temporal logics for hyperproperties*, Principles of Security and Trust (POST 2014), Lecture Notes
in Computer Science 8414, Springer, 2014, pp. 265–284, extended version arXiv:1401.4492: Section 2
(syntax, semantics and Kripke structures). -/
def RootedKripkeStructure.Satisfies [DecidableEq Var] [_infinite : Infinite Var]
    (K : RootedKripkeStructure State Atom) (ψ : Sentence Atom Var) : Prop :=
  K.traces ∈ ψ.hyperproperty

/-! ### Agreement with LTL -/

/-- **Quantifier-free HyperLTL is LTL over the indexed propositions.** Let $\varphi$ be a
quantifier-free HyperLTL formula, that is, an LTL formula whose atoms are the indexed propositions
$a_\pi$, and let $\Pi$ be a partial assignment of traces to trace variables. Let $w$ be the infinite
word whose $i$-th letter is the set of all $a_\pi$ such that $\Pi(\pi)$ is defined and
$a \in \Pi(\pi)[i]$. Then $\Pi$ satisfies $\varphi$ if and only if $w$ satisfies $\varphi$ as an LTL
formula, where an indexed proposition is true at the letters that contain it.

Source: derived here. -/
theorem Assignment.satisfiesLTL_iff_word_satisfies (Γ : Assignment Atom Var)
    (φ : LTL.Formula (Atom × Var)) :
    Γ.SatisfiesLTL φ ↔ LTL.Word.Satisfies (fun (s : Set (Atom × Var)) p => p ∈ s)
      ⟨fun i => {p | ∃ t ∈ Γ p.2, p.1 ∈ t i}⟩ φ := by
  have hdrop (Γ : Assignment Atom Var) (k : ℕ) :
      (⟨fun i => {p | ∃ t ∈ Γ.suffix k p.2, p.1 ∈ t i}⟩ : ωSequence (Set (Atom × Var))) =
        ωSequence.drop k ⟨fun i => {p | ∃ t ∈ Γ p.2, p.1 ∈ t i}⟩ := by
    ext i p
    change (∃ t ∈ (Γ p.2).map (ωSequence.drop k), p.1 ∈ t i) ↔ ∃ t ∈ Γ p.2, p.1 ∈ t (i + k)
    simp [Option.mem_def, ωSequence.get_drop, Nat.add_comm]
  induction φ generalizing Γ with
  | atom | top => rfl
  | not φ ih => exact not_congr (ih Γ)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ Γ) (ihψ Γ)
  | next φ ih => exact (ih _).trans (by rw [hdrop]; rfl)
  | «until» φ ψ ihφ ihψ => simp only [SatisfiesLTL, LTL.Word.Satisfies, ihφ, ihψ, hdrop]

/-! ### Agreement with HyperLTL over path indices -/

-- The quantifier-free formula with a trace variable in place of each path index: `ν (n - 1 - p)`
-- for the index `p < n`.
@[nolint docBlame]
def ofIndexedLTL (ν : ℕ → Var) {n : ℕ} :
    HMuWanted.SynchronousBody Atom n → LTL.Formula (Atom × Var)
  | .atom a p => .atom (a, ν p.rev)
  | .next b => .next (ofIndexedLTL ν b)
  | .until b c => .until (ofIndexedLTL ν b) (ofIndexedLTL ν c)
  | .disj b c => .or (ofIndexedLTL ν b) (ofIndexedLTL ν c)
  | .neg b => .not (ofIndexedLTL ν b)

-- The formula with a trace variable in place of each path index. A quantifier with `n` traces in
-- scope before it binds `ν n`: its own trace gets the index `0`, and the index `p` becomes `p + 1`.
@[nolint docBlame]
def ofIndexed (ν : ℕ → Var) :
    {n : ℕ} → HMuWanted.Prefix (HMuWanted.SynchronousBody Atom) n → Formula Atom Var
  | _, .matrix b => .ltl (ofIndexedLTL ν b)
  | n, .existsPath φ => .ex (ν n) (ofIndexed ν φ)
  | n, .forallPath φ => .all (ν n) (ofIndexed ν φ)

private theorem satisfiesLTL_ofIndexedLTL {ν : ℕ → Var} {n : ℕ}
    (b : HMuWanted.SynchronousBody Atom n) {Γ : Assignment Atom Var}
    {paths : HMuWanted.Assignment Atom n} {j : ℕ}
    (h : ∀ p : Fin n, Γ (ν p.rev) = some (ωSequence.drop j ⟨paths p⟩)) :
    Γ.SatisfiesLTL (ofIndexedLTL ν b) ↔ (fun _ => j) ∈ HMuWanted.synchronousDenote b paths := by
  have hsuffix {j : ℕ} {Γ : Assignment Atom Var}
      (h : ∀ p : Fin n, Γ (ν p.rev) = some (ωSequence.drop j ⟨paths p⟩)) (i : ℕ) (p : Fin n) :
      Γ.suffix i (ν p.rev) = some (ωSequence.drop (j + i) ⟨paths p⟩) := by
    rw [Assignment.suffix, h p, Option.map_some, ωSequence.drop_drop]
  induction b generalizing Γ j with
  | atom a p =>
    change (∃ t ∈ Γ (ν p.rev), a ∈ t 0) ↔ a ∈ paths p j
    rw [h p]
    simp
  | next b ih => exact ih (hsuffix h 1)
  | «until» b c ihb ihc =>
    exact exists_congr fun i => and_congr (ihc (hsuffix h i))
      (forall₂_congr fun j _ => ihb (hsuffix h j))
  | disj b c ihb ihc =>
    simp only [ofIndexedLTL, LTL.Formula.or, Assignment.SatisfiesLTL, ihb h, ihc h,
      HMuWanted.synchronousDenote, Set.mem_union]
    tauto
  | neg b ih => exact not_congr (ih h)

/-- **Agreement with HyperLTL over path indices.** HyperLTL formulas can also refer to the traces by
path indices instead of trace variables. Where $m$ traces are in scope, the indices are
$0, \dots, m - 1$, and $0$ stands for the trace quantified last. A formula with $n$ traces in scope
from the start is evaluated for a set $T$ of traces and traces $t_0, \dots, t_{n - 1}$, and its
temporal operators advance a position on each trace instead of taking suffixes.

Let $\nu_0, \nu_1, \dots$ be pairwise distinct trace variables. For such a formula $\varphi$, let
$\varphi^\nu$ be the HyperLTL formula in which each quantifier binds $\nu_m$, where $m$ traces are
in scope before it, and in which $\nu_{m - 1 - p}$ replaces the index $p$ wherever $m$ traces are in
scope. If $\Pi$ is a partial assignment of traces to variables with $\Pi(\nu_{n - 1 - p}) = t_p$ for
all $p < n$, then $\Pi \models_T \varphi^\nu$ if and only if $\varphi$ holds for $T$ and
$t_0, \dots, t_{n - 1}$. For $n = 0$ there is no condition on $\Pi$, which can be the empty
assignment.

Source: derived here. -/
theorem satisfies_ofIndexed [DecidableEq Var] {ν : ℕ → Var} (hν : ν.Injective)
    {T : ωLanguage (Set Atom)} {n : ℕ}
    (φ : HMuWanted.Prefix (HMuWanted.SynchronousBody Atom) n) {Γ : Assignment Atom Var}
    {paths : HMuWanted.Assignment Atom n} (h : ∀ p : Fin n, Γ (ν p.rev) = some ⟨paths p⟩) :
    Satisfies T Γ (ofIndexed ν φ) ↔
      HMuWanted.hyperLTLSatisfies {t | (⟨t⟩ : ωSequence (Set Atom)) ∈ T} φ paths := by
  have hcons {n : ℕ} {Γ : Assignment Atom Var} {paths : HMuWanted.Assignment Atom n}
      (h : ∀ p : Fin n, Γ (ν p.rev) = some ⟨paths p⟩) (t : ℕ → Set Atom) (p : Fin (n + 1)) :
      Function.update Γ (ν n) (some ⟨t⟩) (ν p.rev) =
        some ⟨(Fin.cons t paths : HMuWanted.Assignment Atom (n + 1)) p⟩ := by
    cases p using Fin.cases with
    | zero => rw [Fin.rev_zero, Fin.val_last, Function.update_self, Fin.cons_zero]
    | succ p =>
      rw [Fin.rev_succ, Fin.val_castSucc, Function.update_of_ne (hν.ne p.rev.isLt.ne), h p,
        Fin.cons_succ]
  induction φ generalizing Γ with
  | matrix b => exact satisfiesLTL_ofIndexedLTL b (j := 0) h
  | existsPath φ ih =>
    exact ⟨fun ⟨t, ht, hs⟩ => ⟨t.get, ht, (ih (hcons h t.get)).1 hs⟩,
      fun ⟨t, ht, hs⟩ => ⟨⟨t⟩, ht, (ih (hcons h t)).2 hs⟩⟩
  | forallPath φ ih =>
    exact ⟨fun hs t ht => (ih (hcons h t)).1 (hs ⟨t⟩ ht),
      fun hs t ht => (ih (hcons h t.get)).2 (hs t.get ht)⟩

end Cslib.HyperLTL
