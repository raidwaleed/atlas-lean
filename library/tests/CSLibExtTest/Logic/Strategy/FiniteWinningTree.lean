/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.Strategy.FiniteWinningTree

/-!
# Opponents with constant observations and trees of height zero
-/

open Cslib Cslib.Logic.StrategyLogic Cslib.Logic.StrategyLogic.ConcurrentGame

variable {Atom I A S : Type*} (G : ConcurrentGame Atom I A S) {B : Set I} {O : B → Type*}
  (o : (i : B) → S → O i) (σ : LocalTuple B A O)

example (ρ : ωSequence S) (h : Compatible (G := G) o σ ρ) :
    ∃ τ, play (localProfile (G := G) o σ (fun _ _ => ()) τ) = ρ :=
  compatible_realized o σ (fun _ _ => ()) h

example (F : Set S) (hfin : ∀ s (a : B → A), (G.successors s a).Finite)
    (hw : Wins (G := G) o σ (fun _ _ => ()) F) :
    ∃ D, ∀ τ, FirstVisitBy F (play (localProfile (G := G) o σ (fun _ => id) τ)) D := by
  obtain ⟨D, hd⟩ := uniform_first_visit o σ (fun _ _ => ()) F hfin hw
  exact ⟨D, hd (fun _ => id)⟩

example (hfin : ∀ s (a : B → A), (G.successors s a).Finite) :
    ∃ σ, Wins (G := G) o σ (fun _ _ => ()) {G.initial} := by
  apply (exists_winning_iff_finite_winning_tree o (fun _ _ => ()) _ hfin).2
  exact ⟨_, root_winning_tree (G := G) o _ rfl⟩
