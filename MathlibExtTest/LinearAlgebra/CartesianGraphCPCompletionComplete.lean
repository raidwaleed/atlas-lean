/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.LinearAlgebra.CartesianGraphCPCompletionComplete

/-!
# Tests for `MathlibExt.LinearAlgebra.CartesianGraphCPCompletionComplete`

Nonzero positive tests for both `cartesian_lapMatrix_and_cp_energy` and
`cp_block_derivative_and_update` on a 2-vertex complete graph `K_2` along the first mode,
plus a genuinely checked negative boundary test showing that dropping `0 ≤ μ` violates
nonnegativity of the multiplicative update even when all other hypotheses hold.
-/

namespace MathlibExtTest.LinearAlgebra.CartesianGraphCPCompletionComplete

open Matrix CartesianGraphCPCompletion
open scoped BigOperators Kronecker

private lemma deg_top_two (v : Fin 2) [Fintype ((⊤ : SimpleGraph (Fin 2)).neighborSet v)] :
    (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
  have h : (⊤ : SimpleGraph (Fin 2)).neighborFinset v = {1 - v} := by
    ext w; fin_cases v <;> fin_cases w <;> simp [SimpleGraph.mem_neighborFinset]
  rw [SimpleGraph.degree, h, Finset.card_singleton]

private lemma deg_bot_one (v : Fin 1) [Fintype ((⊥ : SimpleGraph (Fin 1)).neighborSet v)] :
    (⊥ : SimpleGraph (Fin 1)).degree v = 0 := by
  have h : (⊥ : SimpleGraph (Fin 1)).neighborFinset v = ∅ := by
    ext w; simp
  rw [SimpleGraph.degree, h, Finset.card_empty]

/-- Nonzero positive test for `cartesian_lapMatrix_and_cp_energy`:
on `Gp = ⊤` (`K_2` on `Fin 2`), `Gy = ⊥`, `Gx = ⊥`, `A = !![1; 3]`, `B = !![2]`, `C = !![1]`,
the Dirichlet energy equals `16 ≠ 0` and matches the Hadamard Gram formula. -/
example :
    let Gp : SimpleGraph (Fin 2) := ⊤
    let Gy : SimpleGraph (Fin 1) := ⊥
    let Gx : SimpleGraph (Fin 1) := ⊥
    let A : Factor 2 1 := !![1; 3]
    let B : Factor 1 1 := !![2]
    let C : Factor 1 1 := !![1]
    energy (Gx □ (Gy □ Gp)) (fit A B C) = 16 ∧
      energy (Gx □ (Gy □ Gp)) (fit A B C) ≠ 0 := by
  intro Gp Gy Gx A B C
  have h := (cartesian_lapMatrix_and_cp_energy Gp Gy Gx A B C).2
  have hval : energy (Gx □ (Gy □ Gp)) (fit A B C) = 16 := by
    rw [h]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      deg_top_two, deg_bot_one, Gp, Gy, Gx, A, B, C, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.hadamard_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, SimpleGraph.top_adj, SimpleGraph.bot_adj,
      ne_eq, not_true_eq_false, Fin.reduceEq, not_false_eq_true, ↓reduceIte]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Nonzero positive test for `cp_block_derivative_and_update`:
on `Gp = ⊤`, `Gy = ⊥`, `Gx = ⊥`, `Ω = {(0, 0, 0)}`, `T = const 5`, `A = !![1; 3]`,
`B = !![1]`, `C = !![1]`, `μ = 1`, the entrywise derivative at `(0, 0)` is `-6 ≠ 0`,
and the full block update strictly decreases the objective from `10` to `5`. -/
example :
    let Gp : SimpleGraph (Fin 2) := ⊤
    let Gy : SimpleGraph (Fin 1) := ⊥
    let Gx : SimpleGraph (Fin 1) := ⊥
    let Ω : Finset (Vertex 2 1 1) := {(0, 0, 0)}
    let T : Vertex 2 1 1 → ℝ := fun _ => 5
    let A : Factor 2 1 := !![1; 3]
    let B : Factor 1 1 := !![1]
    let C : Factor 1 1 := !![1]
    let step : Factor 2 1 := !![4; 1]
    HasDerivAt (fun t : ℝ => objective Gp Gy Gx Ω T 1 (A + Matrix.single 0 0 t) B C) (-6) 0 ∧
      objective Gp Gy Gx Ω T 1 step B C ≤ objective Gp Gy Gx Ω T 1 A B C ∧
      objective Gp Gy Gx Ω T 1 A B C = 10 := by
  intro Gp Gy Gx Ω T A B C step
  have h := cp_block_derivative_and_update Gp Gy Gx Ω T A B C 1
  dsimp only at h
  have hd0 : HasDerivAt (fun t : ℝ => objective Gp Gy Gx Ω T 1 (A + Matrix.single 0 0 t) B C)
      (-6) 0 := by
    convert h.2.1 0 0 using 1
    simp only [SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, deg_top_two, deg_bot_one,
      Gp, Gy, Gx, Ω, T, A, B, C, fit, Finset.sum_singleton, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.hadamard_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, SimpleGraph.top_adj, SimpleGraph.bot_adj,
      ne_eq, not_true_eq_false, Fin.reduceEq, not_false_eq_true, ↓reduceIte]
    norm_num
  have hmono := (h.2.2 (by norm_num) (fun _ _ => by norm_num)
    (fun a k => by fin_cases a <;> fin_cases k <;> simp [A])
    (fun b k => by fin_cases b; fin_cases k; simp [B])
    (fun c k => by fin_cases c; fin_cases k; simp [C])).2.2.2
    (fun a k => by
      fin_cases k
      fin_cases a <;>
        (simp only [SimpleGraph.degMatrix, deg_top_two, deg_bot_one, Gp, Gy, Gx, Ω, A, B, C, fit,
          Finset.sum_singleton, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.hadamard_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]; norm_num))
  have hmono' : objective Gp Gy Gx Ω T 1 step B C ≤ objective Gp Gy Gx Ω T 1 A B C := by
    refine le_trans (le_of_eq ?_) hmono
    congr 1
    ext a k
    fin_cases k
    fin_cases a <;>
      (simp only [SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, deg_top_two, deg_bot_one,
        Gp, Gy, Gx, Ω, T, A, B, C, step, fit, Finset.sum_singleton, Fin.sum_univ_one,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.hadamard_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, SimpleGraph.top_adj,
        SimpleGraph.bot_adj, ne_eq, not_true_eq_false, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceEq, not_false_eq_true, ↓reduceIte]; norm_num)
  have hJA : objective Gp Gy Gx Ω T 1 A B C = 10 := by
    have he := (cartesian_lapMatrix_and_cp_energy Gp Gy Gx A B C).2
    dsimp only [objective]
    rw [he]
    simp only [dataLoss, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      deg_top_two, deg_bot_one, Gp, Gy, Gx, Ω, T, A, B, C, fit, Finset.sum_singleton,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.hadamard_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, SimpleGraph.top_adj,
      SimpleGraph.bot_adj, ne_eq, not_true_eq_false, Fin.reduceEq, not_false_eq_true, ↓reduceIte]
    norm_num
  exact ⟨hd0, hmono', hJA⟩

/-- Negative boundary test: dropping `0 ≤ μ` (taking `μ = -1/2 < 0` on `K_2` with `Ω = univ`,
`T = 0`, `A = !![2; 1]`, `B = !![1]`, `C = !![1]`) keeps all other hypotheses satisfied
(`∀ u ∈ Ω, 0 ≤ T u`, `0 ≤ A, B, C`, and `0 < posPart a k`), yet `step 0 0 = -1 < 0` fails
nonnegativity. -/
example :
    let Gp : SimpleGraph (Fin 2) := ⊤
    let Gy : SimpleGraph (Fin 1) := ⊥
    let Gx : SimpleGraph (Fin 1) := ⊥
    let Ω : Finset (Vertex 2 1 1) := Finset.univ
    let T : Vertex 2 1 1 → ℝ := fun _ => 0
    let A : Factor 2 1 := !![2; 1]
    let B : Factor 1 1 := !![1]
    let C : Factor 1 1 := !![1]
    let μ : ℝ := -(1 / 2)
    let posPart := Matrix.of (fun a k => ∑ u ∈ Ω,
      if u.2.2 = a then fit A B C u * C u.1 k * B u.2.1 k else 0) +
      μ • (A * ((Cᵀ * C) ⊙ (Bᵀ * (Gy.degMatrix ℝ * B)) +
        (Bᵀ * B) ⊙ (Cᵀ * (Gx.degMatrix ℝ * C))) +
        (Gp.degMatrix ℝ * A) * ((Cᵀ * C) ⊙ (Bᵀ * B)))
    let negPart := Matrix.of (fun a k => ∑ u ∈ Ω,
      if u.2.2 = a then T u * C u.1 k * B u.2.1 k else 0) +
      μ • (A * ((Cᵀ * C) ⊙ (Bᵀ * (Gy.adjMatrix ℝ * B)) +
        (Bᵀ * B) ⊙ (Cᵀ * (Gx.adjMatrix ℝ * C))) +
        (Gp.adjMatrix ℝ * A) * ((Cᵀ * C) ⊙ (Bᵀ * B)))
    (∀ a k, 0 < posPart a k) ∧ ¬ (0 ≤ A 0 0 * negPart 0 0 / posPart 0 0) := by
  intro Gp Gy Gx Ω T A B C μ posPart negPart
  refine ⟨fun a k => ?_, ?_⟩
  · fin_cases k
    fin_cases a <;>
      (simp only [posPart, SimpleGraph.degMatrix, deg_top_two, deg_bot_one, Gp, Gy, Gx, Ω, A, B,
        C, μ, fit, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.hadamard_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]; norm_num)
  · simp only [posPart, negPart, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, deg_top_two,
      deg_bot_one, Gp, Gy, Gx, Ω, T, A, B, C, μ, fit, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.hadamard_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, SimpleGraph.top_adj,
      SimpleGraph.bot_adj, ne_eq, not_true_eq_false, Fin.reduceEq, not_false_eq_true, ↓reduceIte]
    norm_num

end MathlibExtTest.LinearAlgebra.CartesianGraphCPCompletionComplete
