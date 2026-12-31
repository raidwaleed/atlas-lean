/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.NumberTheory.NarayanaConcatRepdigitsNarayanacowssequenceIsconcattworepdigitsbaseIff

/-! # Examples of two-block base expansions of Narayana numbers -/

open MetaMathlibExt

example : IsConcatTwoRepdigitsBase 5 (narayanaCowsSequence 18) :=
  (narayanaCowsSequence_isConcatTwoRepdigitsBase_iff (n := 18) (b := 5)
    (by decide) (by decide)).2 (by decide)

example : ¬ IsConcatTwoRepdigitsBase 3 (narayanaCowsSequence 6) := by
  intro h
  have mem := (narayanaCowsSequence_isConcatTwoRepdigitsBase_iff (n := 6) (b := 3)
    (by decide) (by decide)).1 h
  revert mem
  decide

example {n b : ℕ} (hn : 18 < n) (hb : 2 ≤ b) (hb9 : b ≤ 9) :
    ¬ IsConcatTwoRepdigitsBase b (narayanaCowsSequence n) := by
  intro h
  have mem := (narayanaCowsSequence_isConcatTwoRepdigitsBase_iff hb hb9).1 h
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at mem
  omega

#print axioms MetaMathlibExt.narayanaCowsSequence_isConcatTwoRepdigitsBase_iff
