/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.IsomorphismRelaxations.StableFractional

namespace CSLibExtTest.Computability.IsomorphismRelaxations.StableFractional

open Finset CSLibExt.Computability.IsomorphismRelaxations
open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]

-- The test applies at a finite stopping round on the whole disjoint union.
example : ∃ k, let f := wlColor (G ⊕g H) (fun _ => ())
    (∀ x y, f k x = f k y → f (k + 1) x = f (k + 1) y) ∧
    ((∃ X : Matrix V W ℝ, (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧
      (∀ j, ∑ i, X i j = 1) ∧ G.adjMatrix ℝ * X = X * H.adjMatrix ℝ) ↔
      univ.val.map (f k ∘ Sum.inl) = univ.val.map (f k ∘ Sum.inr)) := by
  have hs := isEquitableColoring_wlColor_of_le (G ⊕g H) (fun _ => ()) le_rfl
  exact ⟨_, (isEquitableColoring_wlColor_iff_stabilizes _ _ _).mp hs,
    fractional_isomorphism_iff_stable_counts G H hs⟩

-- The total multiplicity rules out a rectangular solution on graphs of different orders.
example (hne : Fintype.card V ≠ Fintype.card W) :
    ¬ ∃ X : Matrix V W ℝ, (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧
      (∀ j, ∑ i, X i j = 1) ∧ G.adjMatrix ℝ * X = X * H.adjMatrix ℝ := by
  intro h
  have hs := isEquitableColoring_wlColor_of_le (G ⊕g H) (fun _ => ()) le_rfl
  have he := (fractional_isomorphism_iff_stable_counts G H hs).mp h
  exact hne (by simpa using congrArg Multiset.card he)

-- Both copies of any graph have identical stable color counts, witnessed by the identity.
example {k : ℕ} (hs : IsEquitableColoring (G ⊕g G) (wlColor (G ⊕g G) (fun _ => ()) k)) :
    let c := wlColor (G ⊕g G) (fun _ => ()) k
    univ.val.map (c ∘ Sum.inl) = univ.val.map (c ∘ Sum.inr) := by
  apply (fractional_isomorphism_iff_stable_counts G G hs).mp
  refine ⟨1, ?_, ?_, ?_, by rw [Matrix.one_mul, Matrix.mul_one]⟩
  · intro i j
    rw [Matrix.one_apply]
    split <;> simp
  · intro i
    simp [Matrix.one_apply]
  · intro j
    simp [Matrix.one_apply]

end CSLibExtTest.Computability.IsomorphismRelaxations.StableFractional
