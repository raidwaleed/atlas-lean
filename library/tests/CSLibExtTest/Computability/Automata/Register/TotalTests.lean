/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.Total
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Cslib.Automata.Register.TotalTests

-- Register 1 must differ from the input before the step. Registers 0 and 1 both change.
private def copyPair : TotalRegisterAutomaton Bool ℕ 4 2 where
  rules := {(0, true, .and (.eq 2) (.neg (.eq 1)), {0, 1}, 1)}

example : copyPair.toLTS.Tr (0, ![4, 5, 6, 7]) (true, 6) (1, ![6, 6, 6, 7]) := by
  refine ⟨_, _, Finset.mem_singleton_self _, ⟨rfl, ?_⟩, ?_⟩
  · change (5 : ℕ) ≠ 6
    decide
  · funext i
    fin_cases i <;> rfl

example (c : TotalRegisterAutomaton.Config ℕ 4 2) :
    ¬ copyPair.toLTS.Tr (0, ![4, 6, 6, 7]) (true, 6) c := by
  rintro ⟨φ, up, ht, hφ, _⟩
  simp only [copyPair, Finset.mem_singleton, Prod.mk.injEq] at ht
  obtain ⟨_, _, rfl, _, _⟩ := ht
  exact hφ.2 rfl

private def reset : TotalRegisterAutomaton Unit ℕ 1 1 where
  rules := {(0, (), .top, {0}, 0)}

private theorem reset_complete : reset.toLTS.Total := by
  constructor
  intro c p
  refine ⟨(0, fun _ => p.2), .top, {0}, ?_, trivial, ?_⟩
  · simp [reset, Subsingleton.elim c.1 0]
  · funext r
    simp [Subsingleton.elim r 0]

-- The final register value is forced, even though the initial value is arbitrary.
example (d : ℕ) : reset.IsSynchronizing [((), d)] := by
  refine ⟨by simp, (0, fun _ => d), Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨reset.post_nonempty reset_complete Set.univ_nonempty _, ?_⟩⟩
  intro c hc
  obtain ⟨b, _, hrun⟩ := LTS.mem_setImageMultistep.mp hc
  obtain ⟨φ, up, ht, _, hval⟩ := (LTS.MTr.singleton_iff _ _ _ _).mp hrun
  simp only [reset, Finset.mem_singleton, Prod.mk.injEq] at ht
  obtain ⟨_, _, _, rfl, _⟩ := ht
  refine Prod.ext (Subsingleton.elim _ _) ?_
  funext r
  simp [hval, Subsingleton.elim r 0]

example {S Atom : Type*} [Finite S] [Infinite Atom] {k n : ℕ}
    (A : TotalRegisterAutomaton S Atom k n) (C : Set (TotalRegisterAutomaton.Config Atom k n))
    (u v : List (S × Atom)) : A.post C (u ++ v) = A.post (A.post C u) v :=
  A.toLTS.setImageMultistep_append C u v

-- With one location and no registers there is only one configuration.
example (A : TotalRegisterAutomaton Unit ℕ 0 1) : ¬ A.IsSynchronizing [] :=
  A.not_isSynchronizing_nil

end Cslib.Automata.Register.TotalTests
