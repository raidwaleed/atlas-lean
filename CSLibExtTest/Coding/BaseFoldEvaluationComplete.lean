/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.BaseFoldEvaluationComplete

/-!
# Tests for `Cslib.CodingTheory.BaseFold.folding_evaluation`
-/

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode Cslib.CodingTheory.BaseFold
open MetaMathlibExt.Complexity.KeyTheorems.Algebrization

namespace CSLibExtTest.Coding.BaseFoldEvaluation

private lemma finSum_inl_zero :
    (finSumFinEquiv (Sum.inl 0 : Fin 1 ⊕ Fin 1) : Fin 2) = 0 := by decide
private lemma finSum_inr_zero :
    (finSumFinEquiv (Sum.inr 0 : Fin 1 ⊕ Fin 1) : Fin 2) = 1 := by decide

/-- A concrete depth-$1$, rate-$1$ foldable linear code over $\mathbb{Q}$ with $G_0 = [1]$,
scales $t_0 = 0 \ne 1 = t_0'$, and $G_1 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
private noncomputable def testFoldable : FoldableLinearCode ℚ 1 1 1 where
  rate_pos := by omega
  base_pos := by omega
  generator
    | ⟨0, _⟩ => !![1]
    | ⟨1, _⟩ => !![1, 1; 0, 1]
  base_rank := by
    have h : (!![(1 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [h, Matrix.rank_one, Fintype.card_fin]
    rfl
  leftScale _ _ := 0
  rightScale _ _ := 1
  scale_ne _ _ := zero_ne_one
  blocks i := by
    fin_cases i
    ext r c
    rcases r with r | r <;> rcases c with c | c <;> fin_cases r <;> fin_cases c <;>
      simp [Matrix.fromBlocks, finSum_inl_zero, finSum_inr_zero]

/-- Positive nonzero test exercising all conjuncts of `folding_evaluation` on `testFoldable`
with message $m = (3, 5)$ and challenge $r = 7$, giving terminal evaluation $v = 3 + 7 \cdot 5 = 38$. -/
example :
    let m : Fin (1 * 2 ^ 1) → ℚ := ![3, 5]
    let r : Fin 1 → ℚ := ![7]
    let w : (i : Fin 2) → Fin ((1 * 1) * 2 ^ i.val) → ℚ := fun
      | ⟨1, _⟩ => encode (testFoldable.generator 1) m
      | ⟨0, _⟩ => foldWord testFoldable 0 (r 0) (encode (testFoldable.generator 1) m)
    let v := MvPolynomial.eval (fun i => r i.rev) (coefficientPolynomial 1 m)
    w 0 = encode (testFoldable.generator 0) (fun _ => v) ∧
    v = 38 ∧
    (w 0 = encode (testFoldable.generator 0) (fun _ => 38) ↔ v = 38) ∧
    MvPolynomial.eval r (coefficientPolynomial 1 m) =
      ∑ a : Fin 1 → Bool, m (coefficientIndex 1 a) *
        multilinearExt (fun b => decide (∀ i, a i = true → b i = true)) r := by
  intro m r w v
  obtain ⟨_hstep, hterm⟩ := folding_evaluation testFoldable
  have h1 := hterm rfl m r w rfl (fun i => by fin_cases i; rfl)
  obtain ⟨hw0, hiff, hbool⟩ := h1
  have hv : v = 38 := by
    have h0 : w 0 0 = 38 := by
      simp [w, foldWord, encode, testFoldable, m, r, halfIndex, finSum_inl_zero, finSum_inr_zero]
      norm_num
    have henc : encode (testFoldable.generator 0) (fun _ => v) 0 = v := by
      simp [encode, testFoldable, Matrix.vecMul, dotProduct]
    have hveq : w 0 0 = v := by rw [hw0, henc]
    linarith
  exact ⟨hw0, hv, hiff 38, hbool r⟩

/-- Genuine negative boundary test: dropping the fold-step hypothesis allows a trajectory with
$w_1 = \mathrm{encode}(G_1, m)$ and $w_0 = 0 \ne \mathrm{encode}(G_0, v)$ (since $v = 38 \ne 0$). -/
example :
    let m : Fin (1 * 2 ^ 1) → ℚ := ![3, 5]
    let r : Fin 1 → ℚ := ![7]
    let wBad : (i : Fin 2) → Fin ((1 * 1) * 2 ^ i.val) → ℚ := fun
      | ⟨1, _⟩ => encode (testFoldable.generator 1) m
      | ⟨0, _⟩ => fun _ => 0
    let v := MvPolynomial.eval (fun i => r i.rev) (coefficientPolynomial 1 m)
    wBad (Fin.last 1) = encode (testFoldable.generator (Fin.last 1)) m ∧
    wBad 0 ≠ encode (testFoldable.generator 0) (fun _ => v) := by
  intro m r wBad v
  refine ⟨rfl, ?_⟩
  obtain ⟨_, hterm⟩ := folding_evaluation testFoldable
  let wGood : (i : Fin 2) → Fin ((1 * 1) * 2 ^ i.val) → ℚ := fun
    | ⟨1, _⟩ => encode (testFoldable.generator 1) m
    | ⟨0, _⟩ => foldWord testFoldable 0 (r 0) (encode (testFoldable.generator 1) m)
  obtain ⟨hw0, _, _⟩ := hterm rfl m r wGood rfl (fun i => by fin_cases i; rfl)
  intro hbad
  have h0 : wBad 0 0 = 0 := rfl
  have h1 : wGood 0 0 = 38 := by
    simp [wGood, foldWord, encode, testFoldable, m, r, halfIndex, finSum_inl_zero, finSum_inr_zero]
    norm_num
  have heq : wBad 0 0 = wGood 0 0 := by rw [hbad, ← hw0]
  linarith

end CSLibExtTest.Coding.BaseFoldEvaluation
