/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.RefinementMappings
public import CSLibExt.Foundations.Semantics.LTS.RefinementMapping
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Data.OmegaSequence.Topology
public import Mathlib.Data.List.Destutter
public import Mathlib.Data.Set.Finite.Basic

/-!
# Machine closure, finite invisible nondeterminism and internal continuity

In the framework of Abadi and Lamport, a specification $S = (\Sigma, F, N, L)$ has a state space
$\Sigma \subseteq E \times I$ of pairs of an externally visible and an internal component, initial
states $F$, a next-state relation $N$ and a supplementary property $L$. Its machine property $M$
is the set of behaviors of the state machine $(F, N)$, its property is $P = M \cap L$, and its
externally visible property $O$ is the set of visible projections of the behaviors in $P$, closed
under adding and removing stuttering steps. This file defines the closure of a set of behaviors
and three conditions on a specification: machine closure, finite invisible nondeterminism and
internal continuity.

The four facts stated in the last paragraph of the repository page *Machine closure, finite
invisible nondeterminism and internal continuity* are not formalized here: every safety property
has a fin specification, every specification of a safety property is internally continuous, every
property has a machine-closed specification, and the externally visible property induced by a fin
state machine is a safety property.

## Main definitions

* `Cslib.AbadiLamport.behaviorClosure`: the closure $\overline{X}$ of a set of behaviors.
* `Cslib.AbadiLamport.IsMachineClosed`: $M = \overline{M \cap L}$.
* `Cslib.AbadiLamport.IsFinProperty`, `Cslib.AbadiLamport.IsFin`: finite invisible
  nondeterminism of a property and of a specification.
* `Cslib.AbadiLamport.IsInternallyContinuousProperty`, `Cslib.AbadiLamport.IsInternallyContinuous`:
  internal continuity of a property and of a specification.

## Conventions

* A specification is given by its four components, as in `Cslib.AbadiLamport.specificationProperty`:
  a set `states : Set (E × I)`, initial states `F : Set states`, a next-state relation
  `N : states → states → Prop` and a set `L : Set (ℕ → states)` of behaviors. A behavior is an
  infinite sequence of states, `ℕ → states`; a property is a set of behaviors.
* The machine property is `{σ | Cslib.LTS.MachineBehavior N F ⟨σ⟩}`, the property
  $P = M \cap L$ is `Cslib.AbadiLamport.specificationProperty` and the externally visible property
  $O$ is `Cslib.AbadiLamport.visibleProperty`.
* The definitions accept an arbitrary set `L` of behaviors as the supplementary property, and
  `Cslib.AbadiLamport.IsFinProperty` and `Cslib.AbadiLamport.IsInternallyContinuousProperty` an
  arbitrary set `P` of behaviors as the property. On the repository page *Refinement mappings prove
  implementation*, which defines specifications, a supplementary property is moreover closed under
  stuttering: two behaviors that differ only by adding or removing stuttering steps of complete
  states are both in it or both outside it. The definitions here do not assume this; it is the
  stutter-invariance hypothesis of `Cslib.AbadiLamport.refinementMapping_implements`.
-/

@[expose] public section

namespace Cslib.AbadiLamport

open Set

/-- **Closure of a set of behaviors.** For a set $X$ of behaviors, infinite sequences of states,
its closure $\overline{X}$ is the set of behaviors all of whose finite prefixes are prefixes of
behaviors in $X$: a behavior $\sigma$ lies in $\overline{X}$ when for every $n$ some $\tau \in X$
has $\tau_i = \sigma_i$ for all $i < n$. It is the closure of $X$ in the topology of ω-sequences,
`Cslib.ωLanguage.closure`.

Source: as defined on the repository page *Machine closure, finite invisible nondeterminism and
internal continuity* (`machine-closure-and-internal-continuity.md` in
`auxiliary-variables-and-refinement-mappings` under `completeness-of-simulation-methods` in
`graph/roadmap/ComputerScience/program-logics-and-verification`), which credits
[M. Abadi and L. Lamport, *The Existence of Refinement Mappings* (Section 2, machine
closure)][abadi1988existence] (not read; unverified). -/
def behaviorClosure {α : Type*} (X : Set (ℕ → α)) : Set (ℕ → α) :=
  {σ | (⟨σ⟩ : ωSequence α) ∈ (ωLanguage.closure (ωLanguage.ofSet {w | w.get ∈ X})).toSet}

/-- **Machine closure.** A specification $S = (\Sigma, F, N, L)$ with machine property $M$, the
set of behaviors of the state machine with initial states $F$ and next-state relation $N$
(`Cslib.LTS.MachineBehavior`), is machine closed if

$$M = \overline{M \cap L},$$

where $M \cap L$ is the property of $S$ (`Cslib.AbadiLamport.specificationProperty`) and
$\overline{X}$ is the closure of a set of behaviors (`Cslib.AbadiLamport.behaviorClosure`).

Source: as defined on the repository page *Machine closure, finite invisible nondeterminism and
internal continuity* (`machine-closure-and-internal-continuity.md` in
`auxiliary-variables-and-refinement-mappings` under `completeness-of-simulation-methods` in
`graph/roadmap/ComputerScience/program-logics-and-verification`), which credits
[M. Abadi and L. Lamport, *The Existence of Refinement Mappings* (Section 2, machine
closure)][abadi1988existence] (not read; unverified). -/
def IsMachineClosed {E I : Type*} (states : Set (E × I)) (F : Set states)
    (N : states → states → Prop) (L : Set (ℕ → states)) : Prop :=
  {σ : ℕ → states | Cslib.LTS.MachineBehavior N F ⟨σ⟩} =
    behaviorClosure (specificationProperty states F N L)

/-- **Finite invisible nondeterminism of a property.** For a property $P$, a set of behaviors over
a state space $\Sigma \subseteq E \times I$, with externally visible property $O$, $P$ is finitely
invisibly nondeterministic (fin) if for every externally visible behavior $\sigma \in O$ and every
$n \ge 0$, the prefix $(\sigma_0, \dots, \sigma_{n-1})$ of $\sigma$ of length $n$ is the projection
of only finitely many finite prefixes of behaviors in $P$, up to the removal of stuttering steps:
the set of the sequences $\natural(\tau_0, \dots, \tau_{m-1})$, over the behaviors $\tau \in P$ and
the lengths $m \ge 0$ with

$$\natural(\tau_0^E, \dots, \tau_{m-1}^E) = \natural(\sigma_0, \dots, \sigma_{n-1}),$$

is finite, where $\tau_i^E$ is the externally visible component of $\tau_i$. Here $\natural$
removes stuttering steps, replacing every run of equal consecutive elements by a single one
(`List.destutter`).

Three conventions make this precise, and they are introduced here: the full prefix
$(\tau_0, \dots, \tau_{m-1})$ may have any length $m$, not only $n$; its visible projection is
compared with the prefix of $\sigma$ after removing stuttering steps from both; and full prefixes
are counted after removing stuttering steps of complete states, pairs of a visible and an internal
component, so that full prefixes that differ only by repeated consecutive states count once.

Source: as defined on the repository page *Machine closure, finite invisible nondeterminism and
internal continuity* (`machine-closure-and-internal-continuity.md` in
`auxiliary-variables-and-refinement-mappings` under `completeness-of-simulation-methods` in
`graph/roadmap/ComputerScience/program-logics-and-verification`), which credits
[M. Abadi and L. Lamport, *The Existence of Refinement Mappings* (Section 3, Definition
1)][abadi1988existence] (not read; unverified). -/
def IsFinProperty {E I : Type*} {states : Set (E × I)} (P : Set (ℕ → states))
    (O : Set (ℕ → E)) : Prop :=
  open scoped Classical in
  ∀ v ∈ O, ∀ n : ℕ, {ρ : List states | ∃ τ ∈ P, ∃ m : ℕ,
    (List.ofFn fun i : Fin m => (τ i).val.1).destutter (· ≠ ·) =
      (List.ofFn fun i : Fin n => v i).destutter (· ≠ ·) ∧
    ρ = (List.ofFn fun i : Fin m => τ i).destutter (· ≠ ·)}.Finite

/-- **Finite invisible nondeterminism of a specification.** A specification
$S = (\Sigma, F, N, L)$ is finitely invisibly nondeterministic (fin) if its property $P = M \cap L$
(`Cslib.AbadiLamport.specificationProperty`) is fin with respect to its externally visible
property $O$ (`Cslib.AbadiLamport.visibleProperty`), in the sense of
`Cslib.AbadiLamport.IsFinProperty`.

Source: as defined on the repository page *Machine closure, finite invisible nondeterminism and
internal continuity* (`machine-closure-and-internal-continuity.md` in
`auxiliary-variables-and-refinement-mappings` under `completeness-of-simulation-methods` in
`graph/roadmap/ComputerScience/program-logics-and-verification`), which credits
[M. Abadi and L. Lamport, *The Existence of Refinement Mappings* (Section 3, Definition
1)][abadi1988existence] (not read; unverified). -/
def IsFin {E I : Type*} (states : Set (E × I)) (F : Set states) (N : states → states → Prop)
    (L : Set (ℕ → states)) : Prop :=
  IsFinProperty (specificationProperty states F N L) (visibleProperty states F N L)

/-- **Internal continuity of a property.** For a property $P$, a set of behaviors over a state
space $\Sigma \subseteq E \times I$, with externally visible property $O$, $P$ is internally
continuous if every behavior $\sigma$ whose externally visible projection
$(\sigma_0^E, \sigma_1^E, \dots)$ lies in $O$ and which lies in the closure $\overline{P}$
(`Cslib.AbadiLamport.behaviorClosure`) lies in $P$.

Source: as defined on the repository page *Machine closure, finite invisible nondeterminism and
internal continuity* (`machine-closure-and-internal-continuity.md` in
`auxiliary-variables-and-refinement-mappings` under `completeness-of-simulation-methods` in
`graph/roadmap/ComputerScience/program-logics-and-verification`), which credits
[M. Abadi and L. Lamport, *The Existence of Refinement Mappings* (Section 6, Definition
2)][abadi1988existence] (not read; unverified). -/
def IsInternallyContinuousProperty {E I : Type*} {states : Set (E × I)} (P : Set (ℕ → states))
    (O : Set (ℕ → E)) : Prop :=
  ∀ σ : ℕ → states, (fun i => (σ i).val.1) ∈ O → σ ∈ behaviorClosure P → σ ∈ P

/-- **Internal continuity of a specification.** A specification $S = (\Sigma, F, N, L)$ is
internally continuous if its property $P = M \cap L$ (`Cslib.AbadiLamport.specificationProperty`)
is internally continuous with respect to its externally visible property $O$
(`Cslib.AbadiLamport.visibleProperty`), in the sense of
`Cslib.AbadiLamport.IsInternallyContinuousProperty`.

Source: as defined on the repository page *Machine closure, finite invisible nondeterminism and
internal continuity* (`machine-closure-and-internal-continuity.md` in
`auxiliary-variables-and-refinement-mappings` under `completeness-of-simulation-methods` in
`graph/roadmap/ComputerScience/program-logics-and-verification`), which credits
[M. Abadi and L. Lamport, *The Existence of Refinement Mappings* (Section 6, Definition
2)][abadi1988existence] (not read; unverified). -/
def IsInternallyContinuous {E I : Type*} (states : Set (E × I)) (F : Set states)
    (N : states → states → Prop) (L : Set (ℕ → states)) : Prop :=
  IsInternallyContinuousProperty (specificationProperty states F N L)
    (visibleProperty states F N L)

end Cslib.AbadiLamport
