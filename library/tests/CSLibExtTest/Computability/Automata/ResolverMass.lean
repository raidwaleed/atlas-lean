/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.ResolverMass
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.NormNum

/-! # Tests for memoryless stochastic resolvers -/

open Cslib Cslib.Automata Cslib.Automata.Acceptor Matrix ResolverMass

-- On false the only successor is true. On true both states are available.
private def coin : NA.FinAcc Bool Bool where
  Tr _ a r := a = true ∨ r = true
  start := {false}
  accept := {true}

private theorem complete : coin.Total := ⟨fun _ _ => ⟨true, Or.inr rfl⟩⟩

private theorem sizes (p a : Bool) : (coin.image p a).ncard = if a then 2 else 1 := by
  cases a
  · have h : coin.image p false = {true} := by ext; simp [coin, LTS.image]
    simp [h]
  · have h : coin.image p true = Set.univ := by ext; simp [coin, LTS.image]
    simp [h]

example : Binary coin := by
  intro p a
  rw [sizes]
  cases a <;> simp

-- The legal weights include 1 and 1/2. A missing edge has zero mass.
example : (uniform coin complete).trans false false false = 0 ∧
    (uniform coin complete).trans false false true = 1 ∧
    (uniform coin complete).trans true false true = 1 / 2 := by
  have h := (uniform_resolver_and_support coin false rfl).2.1 complete false
  refine ⟨(uniform coin complete).supported _ _ _ (by simp [coin]), ?_, ?_⟩
  · rw [(h false true (Or.inr rfl)).1, sizes]
    norm_num
  · rw [(h true true (Or.inr rfl)).1, sizes]
    norm_num

private theorem rejects_nil : [] ∉ language coin := by
  rintro ⟨p, hp, q, hq, h⟩
  have hp' : p = false := hp
  have hq' : q = true := hq
  exact Bool.false_ne_true (hp'.symm.trans ((LTS.MTr.nil_eq _ h).trans hq'))

example (R : Resolver coin) : R.acceptProb false [] = 0 :=
  ((uniform_resolver_and_support coin false rfl).2.2 R).2 [] |>.2.2 rejects_nil

-- The last input fixes acceptance at one or one half for every nonempty word.
example : Resolvable coin (1 / 2) := by
  classical
  let R := uniform coin complete
  refine ⟨complete, by norm_num, false, rfl, R, ?_⟩
  intro w hw
  induction w using List.reverseRecOn with
  | nil => exact (rejects_nil hw).elim
  | append_singleton w a _ =>
    have hs : (w.map R.trans).prod ∈ rowStochastic ℝ Bool := by
      apply list_prod_mem
      intro M hM
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hM
      exact R.stochastic b
    have ht (p : Bool) : R.trans a p true = ((if a then 2 else 1 : ℕ) : ℝ)⁻¹ := by
      rw [← sizes p a]
      exact ((uniform_resolver_and_support coin false rfl).2.1 complete p a true (Or.inr rfl)).1
    have ha : coin.accept = {true} := rfl
    simp only [Resolver.acceptProb, ha, Set.toFinset_singleton, Finset.sum_singleton,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, Matrix.mul_apply,
      ht, ← Finset.sum_mul, sum_row_of_mem_rowStochastic hs]
    cases a <;> norm_num

example : ¬ Resolvable coin 0 := fun h => (lt_irrefl (0 : ℝ)) h.2.1.1

example : ¬ Resolvable coin 2 := fun h => (by norm_num : ¬(2 : ℝ) ≤ 1) h.2.1.2

-- The rejecting sink completes an automaton with no transitions at all.
example :
    let A : NA.FinAcc Unit Unit := { Tr := fun _ _ _ => False, start := {()}, accept := {()} }
    let B := NA.FinAcc.mk A.totalize (some '' A.accept)
    B.Total ∧ none ∉ B.accept ∧ language B = language A := by
  intro A B
  obtain ⟨ht, _, hn, hl⟩ := (uniform_resolver_and_support A () rfl).1
  exact ⟨ht, hn, hl⟩
