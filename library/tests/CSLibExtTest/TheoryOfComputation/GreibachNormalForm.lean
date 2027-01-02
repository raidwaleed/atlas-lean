/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.GreibachNormalForm

/-!
# Tests for the existence of a Greibach normal form

The theorem is applied to two left-recursive grammars that are not in Greibach normal form: one
whose language omits the empty word and one whose language contains it. In both cases the
resulting grammar accepts and rejects the expected words.
-/

namespace Cslib.GreibachNormalFormWanted.Tests

open Cslib.Language

/-- The left-recursive grammar `S → S a | a`. -/
@[reducible] private def leftRecursive : ContextFreeGrammar Unit :=
  ⟨Unit, (), {⟨(), [.nonterminal (), .terminal ()]⟩, ⟨(), [.terminal ()]⟩}⟩

/-- The grammar `S → S S | a S b | ε` of balanced words, with `a = true` and `b = false`. -/
@[reducible] private def balanced : ContextFreeGrammar Bool :=
  ⟨Unit, (), {⟨(), [.nonterminal (), .nonterminal ()]⟩,
    ⟨(), [.terminal true, .nonterminal (), .terminal false]⟩, ⟨(), []⟩}⟩

private theorem leftRecursive_step :
    (⟨(), [.nonterminal (), .terminal ()]⟩ : ContextFreeRule Unit Unit) ∈ leftRecursive.rules := by
  simp

private theorem leftRecursive_stop :
    (⟨(), [.terminal ()]⟩ : ContextFreeRule Unit Unit) ∈ leftRecursive.rules := by
  simp

private theorem balanced_concat :
    (⟨(), [.nonterminal (), .nonterminal ()]⟩ : ContextFreeRule Bool Unit) ∈ balanced.rules := by
  simp

private theorem balanced_wrap :
    (⟨(), [.terminal true, .nonterminal (), .terminal false]⟩ : ContextFreeRule Bool Unit) ∈
      balanced.rules := by
  simp

private theorem balanced_empty :
    (⟨(), []⟩ : ContextFreeRule Bool Unit) ∈ balanced.rules := by
  simp

private theorem leftRecursive_not_isGreibachNormalForm : ¬ IsGreibachNormalForm leftRecursive := by
  intro h
  rcases h.1 _ leftRecursive_step with
    ⟨h, -⟩ | ⟨a, α, h⟩ <;> simp at h

private theorem balanced_not_isGreibachNormalForm : ¬ IsGreibachNormalForm balanced := by
  intro h
  rcases h.1 _ balanced_concat with
    ⟨h, -⟩ | ⟨a, α, h⟩ <;> simp at h

private theorem two_mem_leftRecursive : [(), ()] ∈ leftRecursive.language := by
  have one : Yields leftRecursive [.nonterminal ()] [()] :=
    yields_of_rule leftRecursive_stop (.terminal () .nil)
  exact mem_language_iff_yields.mpr
    (yields_of_rule leftRecursive_step (one.append (.terminal () .nil)))

private theorem nil_not_mem_leftRecursive : [] ∉ leftRecursive.language := by
  have hV : IsValuation leftRecursive (fun _ => {w : List Unit | w ≠ []}) := by
    intro r hr w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · obtain ⟨x, hx, y, -, rfl⟩ := Language.mem_mul.mp hw
      exact fun h => hx (List.append_eq_nil_iff.mp h).1
    · obtain ⟨x, hx, y, -, rfl⟩ := Language.mem_mul.mp hw
      obtain rfl : x = [()] := hx
      exact List.cons_ne_nil _ _
  exact fun h => language_le_of_valuation hV h rfl

private theorem nil_mem_balanced : [] ∈ balanced.language :=
  mem_language_iff_yields.mpr (yields_of_rule balanced_empty .nil)

private theorem concat_mem_balanced : [true, false, true, false] ∈ balanced.language := by
  have empty : Yields balanced [.nonterminal ()] [] :=
    yields_of_rule balanced_empty .nil
  have pair : Yields balanced [.nonterminal ()] [true, false] :=
    yields_of_rule balanced_wrap (.terminal true (empty.append (.terminal false .nil)))
  exact mem_language_iff_yields.mpr
    (yields_of_rule balanced_concat (pair.append pair))

private theorem count_eq_of_mem_balanced {w : List Bool} (hw : w ∈ balanced.language) :
    w.count true = w.count false := by
  let V : Unit → Language Bool := fun _ => {w | w.count true = w.count false}
  have hV : IsValuation balanced V := by
    intro r hr w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · change w ∈ V () * (V () * 1) at hw
      rw [mul_one] at hw
      obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
      change x.count true = x.count false at hx
      change y.count true = y.count false at hy
      change (x ++ y).count true = (x ++ y).count false
      simp [hx, hy]
    · change w ∈ ({[true]} : Language Bool) * (V () * ({[false]} * 1)) at hw
      rw [mul_one] at hw
      obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hy
      obtain rfl : x = [true] := hx
      obtain rfl : v = [false] := hv
      change u.count true = u.count false at hu
      change ([true] ++ (u ++ [false])).count true = ([true] ++ (u ++ [false])).count false
      simp [hu]
    · obtain rfl : w = [] := hw
      rfl
  exact language_le_of_valuation hV hw

/-- A language without the empty word: the grammar in Greibach normal form has no empty output
at its start symbol. -/
example : ¬ IsGreibachNormalForm leftRecursive ∧
    ∃ g' : ContextFreeGrammar Unit, IsGreibachNormalForm g' ∧
      [(), ()] ∈ g'.language ∧ [] ∉ g'.language ∧ ⟨g'.initial, []⟩ ∉ g'.rules := by
  obtain ⟨g', hlang, hg'⟩ := exists_greibachNormalForm leftRecursive
  have hnil : [] ∉ g'.language := hlang ▸ nil_not_mem_leftRecursive
  exact ⟨leftRecursive_not_isGreibachNormalForm, g', hg', hlang ▸ two_mem_leftRecursive, hnil,
    fun h => hnil (mem_language_iff_yields.mpr (yields_of_rule h .nil))⟩

/-- A language with the empty word: the grammar in Greibach normal form keeps it, and still
rejects unbalanced words. -/
example : ¬ IsGreibachNormalForm balanced ∧
    ∃ g' : ContextFreeGrammar Bool, IsGreibachNormalForm g' ∧ [] ∈ g'.language ∧
      [true, false, true, false] ∈ g'.language ∧ [true, true, false] ∉ g'.language := by
  obtain ⟨g', hlang, hg'⟩ := exists_greibachNormalForm balanced
  refine ⟨balanced_not_isGreibachNormalForm, g', hg', hlang ▸ nil_mem_balanced,
    hlang ▸ concat_mem_balanced, fun h => ?_⟩
  rw [hlang] at h
  exact absurd (count_eq_of_mem_balanced h) (by decide)

end Cslib.GreibachNormalFormWanted.Tests
