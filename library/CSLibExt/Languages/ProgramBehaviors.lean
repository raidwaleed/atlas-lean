/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.OperationalSemantics

/-!
Program behaviors and homogeneous semantic preservation after Leroy's
"Formal verification of a realistic compiler" (§2.1), over the operational-semantics anchor.
A behavior is observational: termination or going wrong after a finite label trace, or
reaction with an infinite label trace. Final and stuck configurations stay existential in
`Beh`; every anchor label counts as an observable event, and results are observed only as labels.
Excluded: Leroy's silent divergence (a finite observable trace followed by silent infinite
execution) and any tau companion (the anchor has no tau), cross-language preservation with a label
map, and any soundness claim about a compiler.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.Languages.ProgramBehaviors

open Cslib.Languages.OperationalSemantics

/-- Observable program behaviors over label traces: termination with a finite trace, reaction
with an infinite trace, or going wrong with a finite trace. -/
inductive Behavior (Label : Type v) where
  | terminates (trace : List Label)
  | reacts (trace : Cslib.ωSequence Label)
  | goesWrong (trace : List Label)

/-- The behaviors of `c`: `terminates μs` when an execution from `c` with trace `μs` reaches a
final configuration, `reacts μs` when an infinite execution from `c` has labels `μs`, and
`goesWrong μs` when an execution from `c` with trace `μs` reaches a stuck configuration. -/
def Beh {Config : Type u} {Label : Type v} (S : OpSem Config Label) (c : Config) :
    Set (Behavior Label) :=
  {b | match b with
    | .terminates μs => ∃ c' : Config, S.lts.MTr c μs c' ∧ S.Final c'
    | .reacts μs => ∃ ss : Cslib.ωSequence Config, ss 0 = c ∧ S.lts.OmegaExecution ss μs
    | .goesWrong μs => ∃ c' : Config, S.lts.MTr c μs c' ∧ S.Stuck c'}

/-- `terminates μs` is a behavior of `c` iff an execution from `c` with trace exactly `μs`
reaches a final configuration. -/
theorem terminates_mem_iff {Config : Type u} {Label : Type v} (S : OpSem Config Label)
    {c : Config} {μs : List Label} :
    Behavior.terminates μs ∈ Beh S c ↔ ∃ c' : Config, S.lts.MTr c μs c' ∧ S.Final c' := by
  exact Iff.rfl

/-- `reacts μs` is a behavior of `c` iff an infinite execution starting at `c` has labels
exactly `μs`. -/
theorem reacts_mem_iff {Config : Type u} {Label : Type v} (S : OpSem Config Label)
    {c : Config} {μs : Cslib.ωSequence Label} :
    Behavior.reacts μs ∈ Beh S c ↔
      ∃ ss : Cslib.ωSequence Config, ss 0 = c ∧ S.lts.OmegaExecution ss μs := by
  exact Iff.rfl

/-- `goesWrong μs` is a behavior of `c` iff an execution from `c` with trace exactly `μs`
reaches a stuck configuration. -/
theorem goesWrong_mem_iff {Config : Type u} {Label : Type v} (S : OpSem Config Label)
    {c : Config} {μs : List Label} :
    Behavior.goesWrong μs ∈ Beh S c ↔ ∃ c' : Config, S.lts.MTr c μs c' ∧ S.Stuck c' := by
  exact Iff.rfl

/-- Every configuration terminates, goes wrong, or reacts: the three cases are exhaustive. That
they are not exclusive (a nondeterministic configuration can exhibit more than one) is not proved
here. -/
theorem terminates_or_goesWrong_or_reacts {Config : Type u} {Label : Type v}
    (S : OpSem Config Label) (c : Config) :
    (∃ (μs : List Label) (c' : Config), S.lts.MTr c μs c' ∧ S.Final c') ∨
    (∃ (μs : List Label) (c' : Config), S.lts.MTr c μs c' ∧ S.Stuck c') ∨
    ∃ μs : Cslib.ωSequence Label, Behavior.reacts μs ∈ Beh S c := by
  by_contra! h
  obtain ⟨hterm, hwrong, hreact⟩ := h
  have hsucc : ∀ x : {x // S.Steps c x}, ∃ y : {x // S.Steps c x}, S.Step x.1 y.1 := by
    rintro ⟨x, μs, hmtr⟩
    obtain ⟨μ, y, htr⟩ : ∃ μ y, S.lts.Tr x μ y := by_contra fun h =>
      hwrong μs x hmtr ((OpSem.stuck_iff S).mpr ⟨hterm μs x hmtr, fun μ y htr => h ⟨μ, y, htr⟩⟩)
    exact ⟨⟨y, μs ++ [μ], .comp S.lts hmtr (.single S.lts htr)⟩, μ, htr⟩
  choose next hnext using hsucc
  obtain ⟨ss, μs, h0, hexec⟩ := (OpSem.diverges_iff S).mpr
    ⟨fun n => (next^[n] ⟨c, [], .refl⟩).1, rfl, fun i => by
      simpa only [Function.iterate_succ_apply'] using hnext _⟩
  exact hreact μs ⟨ss, h0, hexec⟩

/-- Every configuration has at least one behavior. -/
theorem exists_behavior {Config : Type u} {Label : Type v} (S : OpSem Config Label) (c : Config) :
    (Beh S c).Nonempty := by
  rcases terminates_or_goesWrong_or_reacts S c with ⟨μs, h⟩ | ⟨μs, h⟩ | ⟨μs, h⟩
  exacts [⟨.terminates μs, h⟩, ⟨.goesWrong μs, h⟩, ⟨.reacts μs, h⟩]

/-- Leroy form (1): source and target share exactly the same behaviors. -/
def Preserves1 {Config : Type u} {Label : Type v} (S T : OpSem Config Label) (src tgt : Config) :
    Prop :=
  Beh S src = Beh T tgt

/-- Leroy form (2): safe sources include all target behaviors. -/
def Preserves2 {Config : Type u} {Label : Type v} (S T : OpSem Config Label) (src tgt : Config) :
    Prop :=
  S.Safe src → Beh T tgt ⊆ Beh S src

/-- Preservation in form (2) sends safe sources to safe targets. -/
theorem Preserves2.safe_target {Config : Type u} {Label : Type v} {S T : OpSem Config Label}
    {src tgt : Config} : Preserves2 S T src tgt → S.Safe src → T.Safe tgt := by
  rintro hpres hsafe d ⟨μs, hmtr⟩ hstuck
  obtain ⟨s, hs, hstuckS⟩ := hpres hsafe (show .goesWrong μs ∈ Beh T tgt from ⟨d, hmtr, hstuck⟩)
  exact hsafe s ⟨μs, hs⟩ hstuckS

/-- Preservation in form (2) composes vertically. -/
theorem Preserves2.trans {Config : Type u} {Label : Type v} {S T U : OpSem Config Label}
    {src mid tgt : Config} : Preserves2 S T src mid → Preserves2 T U mid tgt →
      Preserves2 S U src tgt :=
  fun h1 h2 hsafe => (h2 (h1.safe_target hsafe)).trans (h1 hsafe)

/-- Configurations of the nondeterminism counterexample toy semantics: exactly `a`, `b1` and
`b2`. -/
inductive NondetToyCfg where
  | a
  | b1
  | b2
deriving DecidableEq

/-- Nondeterministic toy: `a` emits `true` to reach `b1` or `false` to reach `b2`. -/
def nondetToy : OpSem NondetToyCfg Bool where
  lts := { Tr := fun x μ y => (x = .a ∧ μ = true ∧ y = .b1) ∨ (x = .a ∧ μ = false ∧ y = .b2) }
  Final := fun c => c = .b1 ∨ c = .b2
  final_terminal := by intro c hc μ s' h; cases c <;> simp_all

/-- Deterministic toy: `a` emits `true` and steps only to `b1`. -/
def detToy : OpSem NondetToyCfg Bool where
  lts := { Tr := fun x μ y => x = .a ∧ μ = true ∧ y = .b1 }
  Final := fun c => c = .b1 ∨ c = .b2
  final_terminal := by intro c hc μ s' h; cases c <;> simp_all

/-- Preservation in form (1) fails from the nondeterministic to the deterministic toy, both
starting at `a`. -/
theorem preserves1_fails_nondet_to_det :
    ¬ Preserves1 nondetToy detToy NondetToyCfg.a NondetToyCfg.a := by
  intro heq
  have hmem : .terminates [false] ∈ Beh nondetToy .a :=
    ⟨.b2, .single _ (.inr ⟨rfl, rfl, rfl⟩), .inr rfl⟩
  rw [show Beh nondetToy .a = Beh detToy .a from heq] at hmem
  obtain ⟨_, hmtr, _⟩ := hmem
  cases ((Cslib.LTS.MTr.singleton_iff detToy.lts _ _ _).mp hmtr).2.1

/-- Preservation in form (2) holds from the nondeterministic to the deterministic toy, both
starting at `a`. -/
theorem preserves2_nondet_to_det :
    Preserves2 nondetToy detToy NondetToyCfg.a NondetToyCfg.a := by
  intro _ b hb
  cases b with
  | terminates μs =>
    obtain ⟨c', hm, hf⟩ := hb
    refine ⟨c', ?_, hf⟩
    clear hf
    generalize NondetToyCfg.a = x at hm ⊢
    induction hm with
    | refl => exact .refl
    | stepL htr _ ih => exact .stepL (.inl htr) ih
  | reacts μs =>
    obtain ⟨ss, _, hexec⟩ := hb
    cases (hexec 0).2.2.symm.trans (hexec 1).1
  | goesWrong μs =>
    obtain ⟨c', _, hst⟩ := hb
    obtain ⟨hnf, hterm⟩ := (OpSem.stuck_iff detToy).mp hst
    cases c'
    exacts [(hterm true .b1 ⟨rfl, rfl, rfl⟩).elim, (hnf (.inl rfl)).elim, (hnf (.inr rfl)).elim]

end Cslib.Languages.ProgramBehaviors
