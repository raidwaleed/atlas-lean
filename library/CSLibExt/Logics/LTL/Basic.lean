/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Linear temporal logic
-/
module

public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import CSLibExt.Logics.LTL.Syntax

/-!
# Linear temporal logic over state sequences

Linear temporal logic (LTL) is interpreted over a single infinite sequence
of states (a run).  Atoms are interpreted by a valuation on states, and the
temporal operators `next` and `until` move along suffixes of the run
(`Cslib.Semantics.shiftSeq`).  The file also gives the LTS-level notions of
satisfaction over all, respectively some, infinite runs from a state.  No
automata-theoretic (Büchi) characterisation is included.

The syntax lives in `CSLibExt.Logics.LTL.Syntax`; the same formulas are interpreted over
canonical CSLib ω-words in `CSLibExt.Logics.LTL.OmegaWord`, and
`CSLibExt.Logics.LTL.OmegaWordBridge` shows the two semantics agree.
The run-level `Satisfies`/`SatisfiesAt` API here is the primary interface for run-based
reasoning: the bakery and induction developments prove against the recursive definition and the
`shiftSeq` lemmas. Clients that need the canonical ω-word form convert through
`Cslib.LTL.satisfies_iff_word_satisfies` and `Cslib.LTL.satisfiesAt_iff_word_satisfiesAt`, so any
run-level result transports to the canonical form by rewriting with those equivalences.
-/

@[expose] public section

namespace Cslib
namespace LTL

universe u

variable {Atom : Type u}

/-- Satisfaction of an LTL formula on a run under a valuation of atoms on
states.  The temporal operators recurse on suffixes of the run. -/
def Satisfies {State : Type*} (valuation : State → Atom → Prop)
    (run : ℕ → State) : Formula Atom → Prop
  | .atom a => valuation (run 0) a
  | .top => True
  | .not φ => ¬ Satisfies valuation run φ
  | .and φ ψ => Satisfies valuation run φ ∧ Satisfies valuation run ψ
  | .next φ => Satisfies valuation (Semantics.shiftSeq run 1) φ
  | .until φ ψ =>
      ∃ k, Satisfies valuation (Semantics.shiftSeq run k) ψ ∧
        ∀ j, j < k → Satisfies valuation (Semantics.shiftSeq run j) φ

/-- Satisfaction at position `k` of a run, i.e. satisfaction on the suffix
starting at `k`. -/
def SatisfiesAt {State : Type*} (valuation : State → Atom → Prop)
    (run : ℕ → State) (k : ℕ) (φ : Formula Atom) : Prop :=
  Satisfies valuation (Semantics.shiftSeq run k) φ

namespace Satisfies

variable {State : Type*} {valuation : State → Atom → Prop} {run : ℕ → State}
  {φ ψ : Formula Atom} {a : Atom}

theorem atom_iff :
    Satisfies valuation run (.atom a) ↔ valuation (run 0) a := Iff.rfl

theorem top_iff :
    Satisfies valuation run (.top : Formula Atom) ↔ True := Iff.rfl

theorem not_iff :
    Satisfies valuation run (.not φ) ↔ ¬ Satisfies valuation run φ := Iff.rfl

theorem and_iff :
    Satisfies valuation run (.and φ ψ) ↔
      Satisfies valuation run φ ∧ Satisfies valuation run ψ := Iff.rfl

theorem next_iff :
    Satisfies valuation run (.next φ) ↔ SatisfiesAt valuation run 1 φ :=
  Iff.rfl

theorem until_iff :
    Satisfies valuation run (.until φ ψ) ↔
      ∃ k, SatisfiesAt valuation run k ψ ∧
        ∀ j, j < k → SatisfiesAt valuation run j φ := Iff.rfl

theorem or_iff :
    Satisfies valuation run (Formula.or φ ψ) ↔
      Satisfies valuation run φ ∨ Satisfies valuation run ψ := by
  exact not_and_or.trans (or_congr not_not not_not)

theorem imp_iff :
    Satisfies valuation run (Formula.imp φ ψ) ↔
      (Satisfies valuation run φ → Satisfies valuation run ψ) := by
  exact or_iff.trans imp_iff_not_or.symm

theorem iff_iff :
    Satisfies valuation run (Formula.iff φ ψ) ↔
      (Satisfies valuation run φ ↔ Satisfies valuation run ψ) := by
  exact (and_congr imp_iff imp_iff).trans iff_iff_implies_and_implies.symm

theorem bot_iff :
    Satisfies valuation run (Formula.bot : Formula Atom) ↔ False := by
  exact ⟨fun h => h trivial, False.elim⟩

/-- An atom at position `k` is the valuation at the `k`-th state. -/
theorem atomAt_iff {k : ℕ} :
    SatisfiesAt valuation run k (.atom a) ↔ valuation (run k) a := by
  change valuation (run (0 + k)) a ↔ valuation (run k) a
  rw [Nat.zero_add]

/-- The expansion law for `until`: either the target holds now, or the
guard holds now and the `until` is postponed by one step. -/
theorem until_expansion :
    Satisfies valuation run (.until φ ψ) ↔
      Satisfies valuation run ψ ∨
        (Satisfies valuation run φ ∧
          Satisfies valuation run (.next (.until φ ψ))) := by
  change _ ↔ _ ∨ (_ ∧ Satisfies valuation (Semantics.shiftSeq run 1) (.until φ ψ))
  simp only [until_iff]
  delta SatisfiesAt
  simp only [Semantics.shiftSeq_add, Nat.add_comm 1]
  constructor
  · rintro ⟨_ | k, hψ, hφ⟩
    · exact .inl hψ
    · exact .inr ⟨hφ 0 k.succ_pos, k, hψ, fun j hj => hφ (j + 1) (Nat.succ_lt_succ hj)⟩
  · rintro (hψ | ⟨hφ, k, hψ, hφs⟩)
    · exact ⟨0, hψ, by simp⟩
    · refine ⟨k + 1, hψ, fun j hj => ?_⟩
      rcases j with _ | j
      · exact hφ
      · exact hφs j (Nat.lt_of_succ_lt_succ hj)

theorem eventually_iff :
    Satisfies valuation run (Formula.eventually φ) ↔
      ∃ k, SatisfiesAt valuation run k φ := by
  exact exists_congr fun _ => and_iff_left (fun _ _ => trivial)

theorem always_iff :
    Satisfies valuation run (Formula.always φ) ↔
      ∀ k, SatisfiesAt valuation run k φ := by
  delta Formula.always
  rw [not_iff, eventually_iff, not_exists]
  exact forall_congr' fun _ => not_not

theorem always_and :
    Satisfies valuation run (Formula.always (.and φ ψ)) ↔
      Satisfies valuation run (Formula.always φ) ∧
        Satisfies valuation run (Formula.always ψ) := by
  simp only [always_iff]
  exact forall_and

theorem eventually_or :
    Satisfies valuation run (Formula.eventually (Formula.or φ ψ)) ↔
      Satisfies valuation run (Formula.eventually φ) ∨
        Satisfies valuation run (Formula.eventually ψ) := by
  simp only [eventually_iff]
  exact (exists_congr fun _ => or_iff).trans exists_or

end Satisfies

/-- `φ` holds on every infinite run of `lts` starting at `state`.  This is
vacuously true when no infinite run starts at `state`, for instance at a
deadlocked state with no outgoing transitions. -/
def ForallRuns {State Label : Type*} (lts : _root_.Cslib.LTS State Label)
    (valuation : State → Atom → Prop) (state : State) (φ : Formula Atom) :
    Prop :=
  ∀ run, run 0 = state → Cslib.LTS.OmegaRun (lts := lts) run → Satisfies valuation run φ

/-- `φ` holds on some infinite run of `lts` starting at `state`. -/
def ExistsRun {State Label : Type*} (lts : _root_.Cslib.LTS State Label)
    (valuation : State → Atom → Prop) (state : State) (φ : Formula Atom) :
    Prop :=
  ∃ run, run 0 = state ∧ Cslib.LTS.OmegaRun (lts := lts) run ∧ Satisfies valuation run φ

theorem forallRuns_always_atom {State Label : Type*}
    {lts : _root_.Cslib.LTS State Label} {valuation : State → Atom → Prop}
    {s : State} {a : Atom} :
    ForallRuns lts valuation s (Formula.always (.atom a)) ↔
      ∀ run, run 0 = s → Cslib.LTS.OmegaRun (lts := lts) run →
        ∀ i, valuation (run i) a := by
  delta ForallRuns
  simp only [Satisfies.always_iff, Satisfies.atomAt_iff]

/-- Safety from reachability: if an atom holds at every state reachable
from `s`, it holds always on every infinite run from `s`. -/
theorem forallRuns_always_atom_of_reachable {State Label : Type*}
    {lts : _root_.Cslib.LTS State Label} {valuation : State → Atom → Prop}
    {s : State} {a : Atom}
    (h : ∀ t, lts.CanReach s t → valuation t a) :
    ForallRuns lts valuation s (Formula.always (.atom a)) := by
  rw [forallRuns_always_atom]
  rintro run rfl hrun i
  exact h _ (Cslib.LTS.canReach_omegaRun_apply hrun i)

/-- If every state reachable from `s` lies on some infinite run from `s`, and the atom holds
at every position of every infinite run from `s`, then the atom holds at every state
reachable from `s`. This is the converse of `forallRuns_always_atom_of_reachable` under that
extra hypothesis, which is needed: no infinite run starts at a deadlocked state, so
`ForallRuns` is vacuous there. -/
theorem reachable_of_forallRuns_always_atom {State Label : Type*}
    {lts : _root_.Cslib.LTS State Label} {valuation : State → Atom → Prop}
    {s : State} {a : Atom}
    (hex : ∀ t, lts.CanReach s t →
      ∃ run, run 0 = s ∧ Cslib.LTS.OmegaRun (lts := lts) run ∧ ∃ i, run i = t)
    (h : ForallRuns lts valuation s (Formula.always (.atom a))) :
    ∀ t, lts.CanReach s t → valuation t a := by
  intro t ht
  obtain ⟨run, hr0, hrun, i, rfl⟩ := hex t ht
  exact forallRuns_always_atom.mp h run hr0 hrun i

theorem existsRun_eventually_atom {State Label : Type*}
    {lts : _root_.Cslib.LTS State Label} {valuation : State → Atom → Prop}
    {s : State} {a : Atom} :
    ExistsRun lts valuation s (Formula.eventually (.atom a)) ↔
      ∃ t, valuation t a ∧
        ∃ run, run 0 = s ∧ Cslib.LTS.OmegaRun (lts := lts) run ∧ ∃ i, run i = t := by
  constructor
  · rintro ⟨run, hr0, hrun, hev⟩
    obtain ⟨i, hi⟩ := Satisfies.eventually_iff.mp hev
    exact ⟨run i, Satisfies.atomAt_iff.mp hi, run, hr0, hrun, i, rfl⟩
  · rintro ⟨t, ht, run, hr0, hrun, i, rfl⟩
    exact ⟨run, hr0, hrun,
      Satisfies.eventually_iff.mpr ⟨i, Satisfies.atomAt_iff.mpr ht⟩⟩

end LTL
end Cslib
