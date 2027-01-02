/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Original formalization by Zeina Migeed (@migeed-z); ported with permission.
-/

/-
# Weak equivalence for extended finite CCS
-/
module

public import CSLibExt.Foundations.Semantics.LTS.ObservationCongruence
public import CSLibExt.Languages.CCS.StrongCongruence

/-!
# Weak equivalence for extended finite CCS

This module develops weak bisimilarity and rooted observational congruence for
the finite CCS language with restriction and relabelling. Silent closures,
weak transitions, and rooted weak transitions are lifted through both static
operators. These constructions establish weak and rooted congruence for
restriction and relabelling, as well as rooted congruence for prefix and
choice in the extended syntax.

The development follows Robin Milner, *Communication and Concurrency*,
Prentice Hall, 1989, Chapter 5 (ISBN 978-0-13-115007-2).
-/

@[expose] public section

namespace Cslib.CCS.StaticProcess

open Cslib.LTS

variable {Name : Type*} [DecidableEq Name]

/-- Specialization of ordinary weak bisimilarity to extended finite CCS. -/
abbrev WeaklyBisimilar (left right : StaticProcess Name) : Prop :=
  lts.HomWeakBisimilarity left right

/-- Specialization of rooted weak bisimilarity to extended finite CCS. -/
abbrev ObservationCongruent (left right : StaticProcess Name) : Prop :=
  Cslib.LTS.RootedWeaklyBisimilar (lts := lts) left right

/-- Silent reductions lift through a fixed restriction context. -/
theorem τSTr.restriction {blocked : List Name}
    {process process' : StaticProcess Name}
    (hclosure : lts.τSTr process process') :
    lts.τSTr (.restriction blocked process) (.restriction blocked process') :=
  Relation.ReflTransGen.lift _ (fun _ _ step => Step.restrict step (allowed_tau _)) _ _ hclosure

/-- Silent reductions lift through a fixed relabelling context. -/
theorem τSTr.relabelling {rename : Relabelling Name}
    {process process' : StaticProcess Name}
    (hclosure : lts.τSTr process process') :
    lts.τSTr (.relabelling rename process) (.relabelling rename process') :=
  Relation.ReflTransGen.lift _ (fun _ _ step => Step.relabel step) _ _ hclosure

/-- A weak transition whose label is allowed by a restriction lifts through
that restriction. -/
theorem STr.restriction {blocked : List Name} {process process' : StaticProcess Name}
    {action : Label Name} (hstep : lts.STr process action process')
    (allowed : Allowed blocked action) :
    lts.STr (.restriction blocked process) action
      (.restriction blocked process') := by
  cases hstep with
  | refl => exact _root_.Cslib.LTS.STr.refl
  | tr hprefix hvis hsuffix =>
      exact _root_.Cslib.LTS.STr.tr (τSTr.restriction hprefix)
        (.restrict hvis allowed) (τSTr.restriction hsuffix)

/-- Relabelling maps weak transitions, including all silent preparation and
cleanup steps. -/
theorem STr.relabelling {rename : Relabelling Name}
    {process process' : StaticProcess Name} {action : Label Name}
    (hstep : lts.STr process action process') :
    lts.STr (.relabelling rename process)
      (relabelAction rename action) (.relabelling rename process') := by
  cases hstep with
  | refl => exact _root_.Cslib.LTS.STr.refl
  | tr hprefix hvis hsuffix =>
      exact _root_.Cslib.LTS.STr.tr (τSTr.relabelling hprefix)
        (.relabel hvis) (τSTr.relabelling hsuffix)

/-- An allowed rooted weak transition lifts through restriction. -/
theorem RootedWeakStep.restriction {blocked : List Name}
    {process process' : StaticProcess Name} {action : Label Name}
    (hstep : Cslib.LTS.RootedWeakStep (lts := lts) process action process')
    (allowed : Allowed blocked action) :
    Cslib.LTS.RootedWeakStep (lts := lts) (.restriction blocked process) action
      (.restriction blocked process') := by
  obtain ⟨before, after, hprefix, hmiddle, hsuffix⟩ := hstep
  exact ⟨.restriction blocked before, .restriction blocked after,
    τSTr.restriction hprefix, .restrict hmiddle allowed,
    τSTr.restriction hsuffix⟩

/-- A rooted weak transition lifts through relabelling. -/
theorem RootedWeakStep.relabelling {rename : Relabelling Name}
    {process process' : StaticProcess Name} {action : Label Name}
    (hstep : Cslib.LTS.RootedWeakStep (lts := lts) process action process') :
    Cslib.LTS.RootedWeakStep (lts := lts) (.relabelling rename process)
      (relabelAction rename action) (.relabelling rename process') := by
  obtain ⟨before, after, hprefix, hmiddle, hsuffix⟩ := hstep
  exact ⟨.relabelling rename before, .relabelling rename after,
    τSTr.relabelling hprefix, .relabel hmiddle,
    τSTr.relabelling hsuffix⟩

/-- Weak simulation is preserved by a fixed restriction context. -/
theorem restrictionLift_isWeakSimulation {blocked : List Name}
    {relation : StaticProcess Name → StaticProcess Name → Prop}
    (hsim : lts.saturate.IsHomSimulation relation) :
    lts.saturate.IsHomSimulation (RestrictionLift blocked relation) := by
  refine _root_.Cslib.LTS.IsSimulation.isSimulation_saturate_left ?_
  rintro _ _ (hrel | hrel) action next hstep
  · obtain ⟨next', hnext', hrel'⟩ := hsim hrel action next (STr.single hstep)
    exact ⟨next', hnext', .base hrel'⟩
  · obtain ⟨source', hsource', allowed, rfl⟩ := restriction_step_iff.1 hstep
    obtain ⟨target', htarget', hrel'⟩ := hsim hrel action source' (STr.single hsource')
    exact ⟨_, STr.restriction htarget' allowed, .restriction hrel'⟩

omit [DecidableEq Name] in
/-- Swapping the two sides of a restriction lift is the same as restriction-lifting
the swapped relation. -/
private theorem flip_restrictionLift {blocked : List Name}
    {relation : StaticProcess Name → StaticProcess Name → Prop} :
    flip (RestrictionLift blocked relation) = RestrictionLift blocked (flip relation) := by
  ext left right
  constructor <;> rintro (hrel | hrel)
  exacts [.base hrel, .restriction hrel, .base hrel, .restriction hrel]

/-- Weak bisimulation is preserved by a fixed restriction context. -/
theorem restrictionLift_isWeakBisimulation {blocked : List Name}
    {relation : StaticProcess Name → StaticProcess Name → Prop}
    (hbisim : lts.IsHomWeakBisimulation relation) :
    lts.IsHomWeakBisimulation
      (RestrictionLift blocked relation) := by
  refine IsBisimulation.isSimulation_iff.2
    ⟨restrictionLift_isWeakSimulation hbisim.isSimulation, ?_⟩
  rw [flip_restrictionLift]
  exact restrictionLift_isWeakSimulation hbisim.flip_isSimulation

/-- Restriction preserves ordinary weak bisimilarity. -/
theorem restriction_weaklyBisimilar_congr (blocked : List Name)
    {left right : StaticProcess Name} (h : WeaklyBisimilar left right) :
    WeaklyBisimilar (.restriction blocked left) (.restriction blocked right) := by
  obtain ⟨relation, hrel, hbisim⟩ := h
  exact ⟨RestrictionLift blocked relation, .restriction hrel,
    restrictionLift_isWeakBisimulation hbisim⟩

/-- Weak simulation is preserved by a fixed relabelling context. -/
theorem relabellingLift_isWeakSimulation {rename : Relabelling Name}
    {relation : StaticProcess Name → StaticProcess Name → Prop}
    (hsim : lts.saturate.IsHomSimulation relation) :
    lts.saturate.IsHomSimulation (RelabellingLift rename relation) := by
  refine _root_.Cslib.LTS.IsSimulation.isSimulation_saturate_left ?_
  rintro _ _ (hrel | hrel) action next hstep
  · obtain ⟨next', hnext', hrel'⟩ := hsim hrel action next (STr.single hstep)
    exact ⟨next', hnext', .base hrel'⟩
  · obtain ⟨sourceAction, source', hsource', rfl, rfl⟩ := relabelling_step_iff.1 hstep
    obtain ⟨target', htarget', hrel'⟩ := hsim hrel sourceAction source' (STr.single hsource')
    exact ⟨_, STr.relabelling htarget', .relabelling hrel'⟩

omit [DecidableEq Name] in
/-- Swapping the two sides of a relabelling lift is the same as relabelling-lifting
the swapped relation. -/
private theorem flip_relabellingLift {rename : Relabelling Name}
    {relation : StaticProcess Name → StaticProcess Name → Prop} :
    flip (RelabellingLift rename relation) = RelabellingLift rename (flip relation) := by
  ext left right
  constructor <;> rintro (hrel | hrel)
  exacts [.base hrel, .relabelling hrel, .base hrel, .relabelling hrel]

/-- Weak bisimulation is preserved by a fixed relabelling context. -/
theorem relabellingLift_isWeakBisimulation {rename : Relabelling Name}
    {relation : StaticProcess Name → StaticProcess Name → Prop}
    (hbisim : lts.IsHomWeakBisimulation relation) :
    lts.IsHomWeakBisimulation
      (RelabellingLift rename relation) := by
  refine IsBisimulation.isSimulation_iff.2
    ⟨relabellingLift_isWeakSimulation hbisim.isSimulation, ?_⟩
  rw [flip_relabellingLift]
  exact relabellingLift_isWeakSimulation hbisim.flip_isSimulation

/-- Relabelling preserves ordinary weak bisimilarity. -/
theorem relabelling_weaklyBisimilar_congr (rename : Relabelling Name)
    {left right : StaticProcess Name} (h : WeaklyBisimilar left right) :
    WeaklyBisimilar (.relabelling rename left) (.relabelling rename right) := by
  obtain ⟨relation, hrel, hbisim⟩ := h
  exact ⟨RelabellingLift rename relation, .relabelling hrel,
    relabellingLift_isWeakBisimulation hbisim⟩

/-- Restriction preserves rooted observational congruence. -/
theorem restriction_observationCongruent_congr (blocked : List Name)
    {left right : StaticProcess Name} (h : ObservationCongruent left right) :
    ObservationCongruent (.restriction blocked left) (.restriction blocked right) := by
  constructor <;> intro action next hstep <;>
    obtain ⟨next, hnext, allowed, rfl⟩ := restriction_step_iff.1 hstep
  · obtain ⟨target, htarget, hrel⟩ := h.1 hnext
    exact ⟨_, RootedWeakStep.restriction htarget allowed,
      restriction_weaklyBisimilar_congr blocked hrel⟩
  · obtain ⟨target, htarget, hrel⟩ := h.2 hnext
    exact ⟨_, RootedWeakStep.restriction htarget allowed,
      restriction_weaklyBisimilar_congr blocked hrel⟩

/-- Relabelling preserves rooted observational congruence. -/
theorem relabelling_observationCongruent_congr (rename : Relabelling Name)
    {left right : StaticProcess Name} (h : ObservationCongruent left right) :
    ObservationCongruent (.relabelling rename left) (.relabelling rename right) := by
  constructor <;> intro action next hstep <;>
    obtain ⟨sourceAction, next, hnext, rfl, rfl⟩ := relabelling_step_iff.1 hstep
  · obtain ⟨target, htarget, hrel⟩ := h.1 hnext
    exact ⟨_, RootedWeakStep.relabelling htarget, relabelling_weaklyBisimilar_congr rename hrel⟩
  · obtain ⟨target, htarget, hrel⟩ := h.2 hnext
    exact ⟨_, RootedWeakStep.relabelling htarget, relabelling_weaklyBisimilar_congr rename hrel⟩

/-- Prefix converts weak equivalence of continuations into observational
congruence. -/
theorem prefix_observationCongruent (action : Label Name)
    {left right : StaticProcess Name} (h : WeaklyBisimilar left right) :
    ObservationCongruent (.prefix action left) (.prefix action right) := by
  constructor <;> intro label next hstep <;> obtain ⟨rfl, rfl⟩ := prefix_step_iff.1 hstep
  · exact ⟨right, rootedWeakStep_of_tr (.prefix _ _), h⟩
  · exact ⟨left, rootedWeakStep_of_tr (.prefix _ _), h⟩

/-- If every step of `source` is also a step of `source'`, then every rooted weak transition of
`source` is also one of `source'`, with the same label and target. -/
private theorem rootedWeakStep_of_step_imp {source source' target : StaticProcess Name}
    {label : Label Name}
    (himp : ∀ {action next}, Step source action next → Step source' action next)
    (hstep : Cslib.LTS.RootedWeakStep (lts := lts) source label target) :
    Cslib.LTS.RootedWeakStep (lts := lts) source' label target := by
  obtain ⟨before, after, hprefix, hmiddle, hsuffix⟩ := hstep
  rcases Relation.ReflTransGen.cases_head hprefix with rfl | ⟨middle, head, tail⟩
  · exact ⟨source', after, .refl, himp hmiddle, hsuffix⟩
  · exact ⟨before, after, τSTr.cons (himp head) tail, hmiddle, hsuffix⟩

theorem RootedWeakStep.choiceLeft {left target right : StaticProcess Name}
    {action : Label Name} (hstep : Cslib.LTS.RootedWeakStep (lts := lts) left action target) :
    Cslib.LTS.RootedWeakStep (lts := lts) (.choice left right) action target :=
  rootedWeakStep_of_step_imp .choiceLeft hstep

theorem RootedWeakStep.choiceRight {right target left : StaticProcess Name}
    {action : Label Name} (hstep : Cslib.LTS.RootedWeakStep (lts := lts) right action target) :
    Cslib.LTS.RootedWeakStep (lts := lts) (.choice left right) action target :=
  rootedWeakStep_of_step_imp .choiceRight hstep

/-- Choice preserves observational congruence componentwise. -/
theorem choice_observationCongruent_congr
    {left₁ left₂ right₁ right₂ : StaticProcess Name}
    (hleft : ObservationCongruent left₁ left₂)
    (hright : ObservationCongruent right₁ right₂) :
    ObservationCongruent (.choice left₁ right₁) (.choice left₂ right₂) := by
  constructor <;> intro action next hstep <;> rcases choice_step_iff.1 hstep with hstep | hstep
  · exact (hleft.1 hstep).imp fun _ h => h.imp_left RootedWeakStep.choiceLeft
  · exact (hright.1 hstep).imp fun _ h => h.imp_left RootedWeakStep.choiceRight
  · exact (hleft.2 hstep).imp fun _ h => h.imp_left RootedWeakStep.choiceLeft
  · exact (hright.2 hstep).imp fun _ h => h.imp_left RootedWeakStep.choiceRight

/-- A silent prefix is eliminated by ordinary weak bisimilarity. -/
theorem tau_prefix_weaklyBisimilar (process : StaticProcess Name) :
    WeaklyBisimilar (.prefix .tau process) process := by
  refine ⟨fun left right => left = .prefix .tau process ∧ right = process ∨ left = right,
    Or.inl ⟨rfl, rfl⟩, _root_.Cslib.LTS.IsSWBisimulation.isWeakBisimulation ?_⟩
  rintro left right (⟨rfl, rfl⟩ | rfl) action <;>
    refine ⟨fun next hstep => ?_, fun next hstep => ?_⟩
  · obtain ⟨rfl, rfl⟩ := prefix_step_iff.1 hstep
    exact ⟨next, STr.refl, Or.inr rfl⟩
  · exact ⟨next, _root_.Cslib.LTS.STr.tr (τSTr.of_tr (.prefix .tau right)) hstep τSTr.refl,
      Or.inr rfl⟩
  · exact ⟨next, STr.single hstep, Or.inr rfl⟩
  · exact ⟨next, STr.single hstep, Or.inr rfl⟩

end Cslib.CCS.StaticProcess
