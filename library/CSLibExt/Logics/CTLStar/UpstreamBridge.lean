/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Original formalization by Adam Kiezun; proofs adapted only to Atlas's
canonical run helper names and light LTS foundations import.
-/
module

public import CSLibExt.Logics.CTLStar.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
import CSLibExt.Foundations.Semantics.LTS.OmegaExecution

/-!
# CTL* state-run semantics and canonical labeled executions

`CSLibExt.Logics.CTLStar.Basic` interprets CTL* on `Cslib.LTS` using the
CSLibExt `OmegaRun` extension: a state sequence `ℕ → State` with an existentially
witnessed label at each step. This file gives the equivalent presentation using
canonical `Cslib.LTS.OmegaExecution`, whose values pair ω-sequences of states and
labels, and proves the two presentations agree (`stateSat_iff_upstream`, `pathSat_iff_upstream`).

The proof is by mutual structural recursion on state and path formulas:
the two statements are proved together, since state satisfaction depends on path
satisfaction (through `E`/`A`) and path satisfaction depends on state
satisfaction (through the `.state` embedding). The run/execution conversion
uses `CSLibExt.Foundations.Semantics.LTS.OmegaExecution`
(`omegaExecution_of_omegaRun`, `omegaRun_of_omegaExecution`,
`shiftSeq_eq_drop`). Selecting labels uses `Classical.choice`; the CTL
embedding still requires seriality.

Main results:

* `Cslib.CTLStar.UpstreamStateSat`, `Cslib.CTLStar.UpstreamPathSat`: CTL* state
  and path satisfaction over canonical labeled executions.
* `Cslib.CTLStar.stateSat_iff_upstream`: state-run and execution-based state
  satisfaction agree on `lts`.
* `Cslib.CTLStar.pathSat_iff_upstream`: the two path presentations agree on
  every infinite run.

## References

* E. A. Emerson, J. Y. Halpern, "Sometimes and Not Never Revisited: On Branching
  Versus Linear Time Temporal Logic", *Journal of the ACM* 33 (1986), 151-178
  (CTL* syntax and semantics).
* E. Grädel, W. Thomas, T. Wilke (eds.), *Automata, Logics, and Infinite Games*,
  LNCS 2500, Springer, 2002, Chapter 2 (branching-time logics over transition
  systems).
-/

@[expose] public section

namespace Cslib
namespace CTLStar

universe u

variable {State Label Atom : Type*} {lts : _root_.Cslib.LTS State Label}
  {valuation : State → Atom → Prop}

/-! ## Canonical labeled-execution semantics -/

mutual

/-- Satisfaction of a CTL* state formula at a state over canonical `Cslib.LTS`:
`E π` holds when some infinite labeled execution from the state satisfies `π`;
`A π` when every infinite labeled execution does. -/
def UpstreamStateSat (lts : _root_.Cslib.LTS State Label)
    (valuation : State → Atom → Prop) : StateFormula Atom → State → Prop
  | .atom a, s => valuation s a
  | .top, _ => True
  | .not φ, s => ¬ UpstreamStateSat lts valuation φ s
  | .and φ ψ, s => UpstreamStateSat lts valuation φ s ∧
      UpstreamStateSat lts valuation ψ s
  | .exists π, s => ∃ oss μs, oss 0 = s ∧ lts.OmegaExecution oss μs ∧
      UpstreamPathSat lts valuation π oss
  | .forall π, s => ∀ oss μs, oss 0 = s → lts.OmegaExecution oss μs →
      UpstreamPathSat lts valuation π oss

/-- Satisfaction of a CTL* path formula on a canonical infinite labeled execution:
`next` drops the first state, while `until` asks for a target position with the guard
before it. -/
def UpstreamPathSat (lts : _root_.Cslib.LTS State Label)
    (valuation : State → Atom → Prop) : PathFormula Atom → ωSequence State → Prop
  | .state φ, oss => UpstreamStateSat lts valuation φ (oss 0)
  | .not π, oss => ¬ UpstreamPathSat lts valuation π oss
  | .and π ρ, oss => UpstreamPathSat lts valuation π oss ∧
      UpstreamPathSat lts valuation ρ oss
  | .next π, oss => UpstreamPathSat lts valuation π (oss.drop 1)
  | .until π ρ, oss =>
      ∃ k, UpstreamPathSat lts valuation ρ (oss.drop k) ∧
        ∀ j, j < k → UpstreamPathSat lts valuation π (oss.drop j)

end

/-! ## The bridge -/

mutual

/-- **CTL* state-sequence/execution bridge, state formulas.** CTL* state satisfaction
over `lts` agrees with satisfaction quantified over canonical `OmegaExecution`s. -/
theorem stateSat_iff_upstream (φ : StateFormula Atom) (s : State) :
    StateSat lts valuation φ s ↔
      UpstreamStateSat (lts) valuation φ s := by
  cases φ with
  | atom | top => exact Iff.rfl
  | not φ => exact not_congr (stateSat_iff_upstream φ s)
  | and φ ψ => exact and_congr (stateSat_iff_upstream φ s) (stateSat_iff_upstream ψ s)
  | «exists» π =>
    constructor
    · rintro ⟨run, h0, hrun, hpath⟩
      obtain ⟨μs, hμs⟩ := LTS.omegaExecution_of_omegaRun hrun
      exact ⟨⟨run⟩, μs, h0, hμs, (pathSat_iff_upstream π hrun).mp hpath⟩
    · rintro ⟨oss, μs, h0, hex, hpath⟩
      have hrun := LTS.omegaRun_of_omegaExecution hex
      exact ⟨_, h0, hrun, (pathSat_iff_upstream π hrun).mpr hpath⟩
  | «forall» π =>
    constructor
    · intro hall oss μs h0 hex
      have hrun := LTS.omegaRun_of_omegaExecution hex
      exact (pathSat_iff_upstream π hrun).mp (hall _ h0 hrun)
    · intro hall run h0 hrun
      obtain ⟨μs, hμs⟩ := LTS.omegaExecution_of_omegaRun hrun
      exact (pathSat_iff_upstream π hrun).mpr (hall ⟨run⟩ μs h0 hμs)

/-- **CTL* state-sequence/execution bridge, path formulas.** CTL* path
satisfaction on a state run agrees with the canonical labeled-execution
presentation on the same state sequence. -/
theorem pathSat_iff_upstream (π : PathFormula Atom) {run : ℕ → State}
    (hrun : LTS.OmegaRun (lts := lts) run) :
    PathSat lts valuation π run ↔
      UpstreamPathSat (lts) valuation π ⟨run⟩ := by
  have hdrop (σ : PathFormula Atom) (j : ℕ) :=
    Iff.of_eq (congrArg (UpstreamPathSat lts valuation σ) (LTS.shiftSeq_eq_drop run j))
  cases π with
  | state φ => exact stateSat_iff_upstream φ (run 0)
  | not π => exact not_congr (pathSat_iff_upstream π hrun)
  | and π ρ => exact and_congr (pathSat_iff_upstream π hrun) (pathSat_iff_upstream ρ hrun)
  | next π => exact (pathSat_iff_upstream π (LTS.omegaRun_shift hrun 1)).trans (hdrop π 1)
  | «until» π ρ =>
    exact exists_congr fun k => and_congr
      ((pathSat_iff_upstream ρ (LTS.omegaRun_shift hrun k)).trans (hdrop ρ k))
      (forall₂_congr fun j _ =>
        (pathSat_iff_upstream π (LTS.omegaRun_shift hrun j)).trans (hdrop π j))

end

end CTLStar
end Cslib
