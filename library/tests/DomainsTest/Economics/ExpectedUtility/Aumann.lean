/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ExpectedUtility.Aumann
import Mathlib.Tactic.FunProp

/-!
# Comparing two prize probabilities

For lotteries on three prizes, compare both probabilities at zero and one by weak dominance.
Some expected utility respects all strict comparisons and ties for this relation.
-/

open Convexity MathlibExt.Economics.ExpectedUtility Set

example :
    let P := fun p q : StdSimplex ℝ (Fin 3) =>
      q.weights 0 ≤ p.weights 0 ∧ q.weights 1 ≤ p.weights 1
    ∃ u : Fin 3 → ℝ, ∀ p q, (StrictPref P p q → expectedUtility u q < expectedUtility u p) ∧
      (P p q ∧ P q p → expectedUtility u p = expectedUtility u q) := by
  intro P
  refine aumann_utility P (fun p => ⟨le_rfl, le_rfl⟩)
    (fun _ _ _ h g => ⟨g.1.trans h.1, g.2.trans h.2⟩) ?_ ?_
  · intro p q r a ha hb
    simp only [P, mix_weights, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      add_le_add_iff_right, mul_le_mul_iff_right₀ ha]
  · let W := fun p : StdSimplex ℝ (Fin 3) => ⇑p.weights
    have closed : IsClosed (range W) := by
      unfold W
      rw [StdSimplex.range_toFun_comp_weights]
      exact (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    let V := fun i : Fin 3 => {z : (Fin 3 → ℝ) × (Fin 3 → ℝ) | z.2 i ≤ z.1 i}
    have cv (i) : IsClosed (V i) := isClosed_le (by fun_prop) (by fun_prop)
    convert (closed.prod closed).inter ((cv 0).inter (cv 1)) using 1
    ext ⟨x, y⟩
    constructor
    · rintro ⟨p, q, h, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨⟨mem_range_self p, mem_range_self q⟩, h⟩
    · rintro ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, h⟩
      change W p = x at hp
      change W q = y at hq
      subst x y
      exact ⟨p, q, h, rfl⟩
