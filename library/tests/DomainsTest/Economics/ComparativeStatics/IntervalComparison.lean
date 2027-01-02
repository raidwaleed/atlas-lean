/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ComparativeStatics.IntervalComparison
import Mathlib.Tactic.NormNum

open IntervalComparison MathlibExt.Economics Set

-- On a chain with gaps, ties for the first objective allow the second to prefer the right.
example (a b : ({0, 2, 5} : Set ℝ)) :
    Strong (utilityChoice (fun _ => 0) (Icc a b)) (utilityChoice Subtype.val (Icc a b)) := by
  have hg : StrictMono (fun x : ({0, 2, 5} : Set ℝ) => x.val) := Subtype.strictMono_coe _
  have h : SingleCrossing (fun _ => 0) (fun x : ({0, 2, 5} : Set ℝ) => x.val) :=
    fun _ _ hlt => ⟨fun _ => (hg hlt).le, fun _ => hg hlt⟩
  exact h.dominates.strong_utilityChoice a b

-- Ties for the second objective force ties for the first at an optimal right endpoint.
example (X : Set ℝ) (f : X → ℝ)
    (h : ∀ x y : X, x ≤ y →
      Strong (utilityChoice f (Icc x y)) (utilityChoice (fun _ => 0) (Icc x y)))
    (a b : X) (hab : a < b) (hb : IsMaxOn f (Icc a b) b) : f a = f b := by
  have hd := (interval_dominance_iff X f (fun _ => 0)
    (fun x _ hxy => ⟨x, left_mem_Icc.mpr hxy, fun _ _ => le_rfl⟩)).mpr h
  exact le_antisymm (isMaxOn_iff.mp hb a (left_mem_Icc.mpr hab.le))
    (le_of_not_gt fun hlt => (lt_irrefl _) ((hd a b hab hb).2 hlt))

-- A strict interior peak prevents the comparison of the two tied endpoints.
example : ∃ f g : Fin 3 → ℝ, Dominates f g ∧ ¬ SingleCrossing f g := by
  let f : Fin 3 → ℝ := fun i => if i = 1 then 1 else 0
  let g : Fin 3 → ℝ := fun i => if i = 2 then -1 else f i
  refine ⟨f, g, ?_, ?_⟩
  · intro x y hxy hy
    by_cases h : y = 2
    · subst y
      have hx : x ≤ 1 := by omega
      have hbad := isMaxOn_iff.mp hy 1 ⟨hx, by decide⟩
      norm_num [f] at hbad
    · have hx : x ≠ 2 := by omega
      have hle := isMaxOn_iff.mp hy x (left_mem_Icc.mpr hxy.le)
      simp [g, h, hx, hle]
  · intro h
    have hbad := (h 0 2 (by decide)).1 (by norm_num [f])
    norm_num [g, f] at hbad

-- The nonempty interval [0,1] need not admit a maximizer for the second objective.
example (f : ℝ → ℝ) :
    Strong (utilityChoice f (Icc 0 1))
      (utilityChoice (fun x => if x = 1 then 0 else x) (Icc (0 : ℝ) 1)) := by
  intro a _ b hb
  have h₀ : 0 ≤ b := hb.1.1
  have h₁ : b ≤ 1 := hb.1.2
  rcases h₁.eq_or_lt with rfl | hlt
  · have hbad := hb.2 (1 / 2) (by constructor <;> norm_num)
    norm_num at hbad
  · obtain ⟨c, hbc, hc⟩ := exists_between hlt
    have hbad := hb.2 c ⟨h₀.trans hbc.le, hc.le⟩
    simp [hc.ne, hlt.ne, hbc.not_ge] at hbad
