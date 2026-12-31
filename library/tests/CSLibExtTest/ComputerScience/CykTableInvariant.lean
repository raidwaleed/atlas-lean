/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.CykTableInvariant
import CSLibExt.Computability.Languages.ContextFree.Yields

/-!
# Tests: CYK table invariant for position domains

A grammar with one binary and one lexical rule on two positions: a cell that contains a nonterminal,
and a cell that is empty since the domain of a position is empty.
-/

open Cslib.Language CSLibExt.ComputerScience.CykTable
open WantedExt.ComputerScience.CykTableInvariantWanted (cyk_table_invariant)

namespace CSLibExtTest.ComputerScience.CykTableInvariant

/-- The grammar with the rules `S → A A` and `A → true`, where `S` is `false` and `A` is `true`. -/
private def G : ContextFreeGrammar Bool where
  NT := Bool
  initial := false
  rules := ({⟨false, [.nonterminal true, .nonterminal true]⟩, ⟨true, [.terminal true]⟩} :
    Finset (ContextFreeRule Bool Bool))

private lemma mem_rules (r : ContextFreeRule Bool Bool) : r ∈ G.rules ↔
    r = ⟨false, [.nonterminal true, .nonterminal true]⟩ ∨ r = ⟨true, [.terminal true]⟩ := by
  change r ∈ ({_, _} : Finset (ContextFreeRule Bool Bool)) ↔ _
  rw [Finset.mem_insert, Finset.mem_singleton]

private lemma forms : ∀ r ∈ G.rules,
    (∃ a : Bool, r.output = [Symbol.terminal a]) ∨
    (∃ B : G.NT, r.output = [Symbol.nonterminal B]) ∨
    (∃ B C : G.NT, r.output = [Symbol.nonterminal B, Symbol.nonterminal C]) := by
  intro r hr
  rcases (mem_rules r).1 hr with rfl | rfl
  · exact Or.inr (Or.inr ⟨true, true, rfl⟩)
  · exact Or.inl ⟨true, rfl⟩

/-- With both domains equal to `{true, false}`, the cell spanning both positions contains `S`. The
proof uses the yield `true true`. -/
example : (false : G.NT) ∈ cykTable G (fun _ : Fin 2 => {true, false}) 0 2 := by
  refine (cyk_table_invariant G forms two_pos _ 0 2 two_pos le_rfl false).2 ⟨[true, true], ?_, ?_⟩
  · have hA : Yields G [.nonterminal true] [true] :=
      yields_of_rule (r := ⟨true, [.terminal true]⟩) ((mem_rules _).2 (Or.inr rfl))
        (.terminal true .nil)
    have hS : Yields G [.nonterminal true, .nonterminal true] [true, true] := Yields.append hA hA
    let r : ContextFreeRule Bool G.NT := ⟨false, [.nonterminal true, .nonterminal true]⟩
    exact derives_of_yields (yields_of_rule (r := r) ((mem_rules r).2 (Or.inl rfl)) hS)
  · exact ⟨fun _ => true, by simp, rfl⟩

/-- With first domain `{true}` and second domain empty, the cell spanning both positions is empty.
-/
example (A : G.NT) : A ∉ cykTable G (fun p : Fin 2 => if p = 1 then ∅ else {true}) 0 2 := by
  intro h
  obtain ⟨w, -, x, hx, -⟩ := (cyk_table_invariant G forms two_pos _ 0 2 two_pos le_rfl A).1 h
  simpa using hx 1

end CSLibExtTest.ComputerScience.CykTableInvariant
