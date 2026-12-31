/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.GridMedian
import Mathlib.Data.Fin.VecNotation

/-! # Integer median schemes with ties and asymmetric coalitions -/

namespace MathlibExtTest.GameTheory.SocialChoice.GridMedian

open MathlibExt.GameTheory.SocialChoice.GridMedian Set

-- On a singleton interval even the empty electorate has exactly one possible outcome.
example (a : ℤ) (p : Fin 0 → ℤ) :
    ∃! y : ℤ, GeneralizedMedian a a (fun _ => univ) p y := by
  apply existsUnique_generalizedMedian
  · refine ⟨le_rfl, fun _ _ _ _ T _ => mem_univ T, fun _ _ _ _ _ => Subset.rfl,
      rfl, mem_univ _, ?_⟩
    simp
  · exact fun j => Fin.elim0 j

-- Voter 0 suffices everywhere. Voter 1 suffices only from 2 onward.
private def family (i : ℤ) : Set (Set (Fin 3)) :=
  {S | i = 3 ∨ 0 ∈ S ∨ 2 ≤ i ∧ 1 ∈ S}

private theorem valid : LeftCoalitions 0 3 family := by
  refine ⟨by decide, ?_, ?_, ?_, Or.inr (Or.inl (mem_univ _)), ?_⟩
  · intro i _ S hS T hST
    exact hS.imp_right fun h => h.imp (@hST 0) fun h => ⟨h.1, hST h.2⟩
  · intro i _ j hj hij S hS
    rcases hS with h | h | ⟨h, hS⟩
    · exact Or.inl (le_antisymm hj.2 (h ▸ hij))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.trans hij, hS⟩)
  · exact eq_univ_of_forall fun _ => Or.inl rfl
  · intro i hi
    simp [family, hi.2.ne]

private def low : Icc (0 : ℤ) 3 := ⟨0, by decide⟩
private def high : Icc (0 : ℤ) 3 := ⟨3, by decide⟩

example : rule valid (fun _ => low) = low ∧ rule valid (fun _ => high) = high :=
  ⟨rule_unanimous valid low, rule_unanimous valid high⟩

-- Exchanging two reports changes the result from 0 to 2, despite identical peak counts.
example : (rule valid ![low, high, high] : ℤ) = 0 ∧
    (rule valid ![high, low, high] : ℤ) = 2 := by
  constructor
  · apply le_antisymm _ (rule valid ![low, high, high]).property.1
    exact ((rule_spec valid _).le_iff low.property).2 (Or.inr (Or.inl (by decide)))
  · have h := rule_spec valid ![high, low, high]
    have hu := (h.le_iff (i := 2) (by decide)).2 (Or.inr (Or.inr ⟨le_rfl, by decide⟩))
    have hl : ¬ (rule valid ![high, low, high] : ℤ) ≤ 1 := by
      rw [h.le_iff (by decide)]
      simp [family, high]
    omega

-- The winning peak counts at the threshold, even when another voter ties it.
example : let mid : Icc (0 : ℤ) 3 := ⟨1, by decide⟩
    (rule valid ![mid, mid, high] : ℤ) = 1 := by
  intro mid
  have h := rule_spec valid ![mid, mid, high]
  have hu := (h.le_iff (i := 1) (by decide)).2 (Or.inr (Or.inl (by decide)))
  have hl : ¬ (rule valid ![mid, mid, high] : ℤ) ≤ 0 := by
    rw [h.le_iff (by decide)]
    simp [family, mid]
  omega

-- Coordinates can have different intervals and different systems.
example {n d : ℕ} {a b : Fin d → ℤ} {L : Fin d → ℤ → Set (Set (Fin n))}
    (h : ∀ k, LeftCoalitions (a k) (b k) (L k)) (x : (k : Fin d) → Icc (a k) (b k)) :
    gridRule h (fun _ => x) = x := by
  funext k
  exact rule_unanimous (h k) (x k)

end MathlibExtTest.GameTheory.SocialChoice.GridMedian
