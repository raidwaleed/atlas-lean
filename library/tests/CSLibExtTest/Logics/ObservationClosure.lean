/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.ObservationClosure

open Cslib Cslib.Temporal ObservationClosure

-- Even an empty hyperproperty admits a decomposition.
example : ∃ P L : Hyperproperty Unit, IsHypersafety P ∧ IsHyperliveness L ∧ P ∩ L = ∅ := by
  obtain ⟨P, L, hp, hl, h⟩ := ((safety_liveness_and_rectangle.{0, 0, 0} Unit).1 ∅).1
  exact ⟨P, L, hp, hl, h.symm⟩

-- The empty system is a subset of every satisfying system.
example {S : Type*} [Nonempty S] {H : Hyperproperty S} (hs : IsHypersafety H) (h : H.Nonempty) :
    (⊥ : ωLanguage S) ∈ H := by
  obtain ⟨T, hT⟩ := h
  exact ((safety_liveness_and_rectangle.{_, 0, 0} S).1 H).2 hs bot_le hT

-- Constant traces of bit pairs realize all four combinations of the two projected streams.
example :
    let high := ωSequence.map (@Prod.fst Bool Bool)
    let low := ωSequence.map (@Prod.snd Bool Bool)
    ¬ IsLowerSet (gni high low) ∧ ¬ IsHypersafety (gni high low) := by
  intro high low
  have hinj : Function.Injective (ωSequence.const (α := Bool)) :=
    fun _ _ h => congrArg (fun t : ωSequence Bool => t 0) h
  exact (safety_liveness_and_rectangle (Bool × Bool)).2 high low ωSequence.const ωSequence.const
    hinj hinj fun i j => ⟨ωSequence.const (i, j), rfl, rfl⟩

-- If either projection is constant, every system already has the required witnesses.
example {S High Low : Type*} (high : ωSequence S → High) (low : ωSequence S → Low)
    (hc : (∀ x y, high x = high y) ∨ (∀ x y, low x = low y)) : gni high low = Set.univ := by
  apply Set.eq_univ_of_forall
  intro T x hx y hy
  rcases hc with h | h
  · exact ⟨y, hy, h y x, rfl⟩
  · exact ⟨x, hx, rfl, h x y⟩
