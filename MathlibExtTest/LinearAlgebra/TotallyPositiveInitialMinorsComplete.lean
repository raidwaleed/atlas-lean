/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TotallyPositiveInitialMinorsComplete
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.TotallyPositiveInitialMinorsCompleteTest

/-- Positive test for `hasPositiveMinors_iff_initial_minors_pos`: the 3×3 Vandermonde matrix
with rows `(1, 1, 1)`, `(1, 2, 4)`, `(1, 3, 9)` has all initial minors positive, hence is
totally positive. -/
example :
    Matrix.HasPositiveMinors (!![1, 1, 1; 1, 2, 4; 1, 3, 9] : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [hasPositiveMinors_iff_initial_minors_pos]
  intro k i₀ j₀ hi hj h0
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · simp
  · rcases (show i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 by omega) with rfl | rfl | rfl <;>
      simp [Matrix.det_unique]
  · rcases (show i₀ = 0 ∨ i₀ = 1 by omega) with rfl | rfl <;>
      rcases (show j₀ = 0 ∨ j₀ = 1 by omega) with rfl | rfl <;>
      (simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Nat.zero_add, Fin.val_zero, Fin.val_one, Fin.mk_zero, Fin.mk_one]; norm_num)
  · have hi0 : i₀ = 0 := by omega
    have hj0 : j₀ = 0 := by omega
    subst hi0; subst hj0
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.zero_add, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.mk_zero, Fin.mk_one]
    norm_num

/-- Positive test for `generalizedHyperFibonacci_hankel_det` at `(p, a, b) = (2, 1, 3)`, `r = 1`,
`n = 2` (nonzero determinant `48`). -/
example :
    (Matrix.of fun i j : Fin 3 =>
      generalizedHyperFibonacci 2 1 3 1 (2 + i + j)).det = 48 := by
  have h := generalizedHyperFibonacci_hankel_det 2 1 3 1 2
  simpa using h

/-- Positive test for `generalizedHyperFibonacci_toeplitz_det_eventually_pos_of_le` at
`(p, a, b) = (2, 1, 3)`, `r = 2`, `m = 2`. -/
example :
    ∃ N : ℕ, ∀ n ≥ N, 0 < (Matrix.of fun i j : Fin 2 =>
      generalizedHyperFibonacci 2 1 3 2 (n + i - j)).det :=
  generalizedHyperFibonacci_toeplitz_det_eventually_pos_of_le 2 1 3 (by decide) (by decide)
    (by decide) 2 2 (by decide) (by decide) (by decide)

/-- Positive test for `generalizedHyperFibonacci_toeplitz_hasPositiveMinors` (both `Δ > 0` and
`Δ < 0` branches). -/
example :
    (∃ N : ℕ, ∀ n ≥ N, Matrix.HasPositiveMinors (Matrix.of fun i j : Fin 3 =>
      (generalizedHyperFibonacci 1 2 1 1 (2 * n + i - j) : ℝ))) ∧
    (∃ N : ℕ, ∀ n ≥ N, Matrix.HasPositiveMinors (Matrix.of fun i j : Fin 3 =>
      (generalizedHyperFibonacci 1 1 3 1 (2 * n + 1 + i - j) : ℝ))) :=
  ⟨(generalizedHyperFibonacci_toeplitz_hasPositiveMinors 1 2 1 (by decide) (by decide)
      (by decide) 1 (by decide)).1 (by decide),
    (generalizedHyperFibonacci_toeplitz_hasPositiveMinors 1 1 3 (by decide) (by decide)
      (by decide) 1 (by decide)).2 (by decide)⟩

/-- Positive test for `generalizedHyperFibonacci_toeplitz_positiveMinors_le` at
`(p, a, b) = (2, 1, 1)`, `r = 2`. -/
example :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ 3, ∀ (rows cols : Fin k → Fin 4),
      StrictMono rows → StrictMono cols →
        0 < ((Matrix.of fun i j : Fin 4 =>
          (generalizedHyperFibonacci 2 1 1 2 (n + i - j) : ℝ)).submatrix rows cols).det :=
  generalizedHyperFibonacci_toeplitz_positiveMinors_le 2 1 1 (by decide) (by decide)
    (by decide) 2 (by decide)

/-- Positive test for `hyperPFibonacci_toeplitz_hasPositiveMinors` at `p = 2`, `r = 1`. -/
example :
    (∃ N : ℕ, ∀ n ≥ N, Matrix.HasPositiveMinors (Matrix.of fun i j : Fin 3 =>
      (generalizedHyperFibonacci 2 0 1 1 (2 * n + 1 + i - j) : ℝ))) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ 2, ∀ (rows cols : Fin k → Fin 3),
      StrictMono rows → StrictMono cols →
        0 < ((Matrix.of fun i j : Fin 3 =>
          (generalizedHyperFibonacci 2 0 1 1 (n + i - j) : ℝ)).submatrix rows cols).det) :=
  hyperPFibonacci_toeplitz_hasPositiveMinors 2 (by decide) 1 (by decide)

/-- Positive test for `hyperPLucas_toeplitz_hasPositiveMinors` at `p = 2`, `r = 1`. -/
example :
    (∃ N : ℕ, ∀ n ≥ N, Matrix.HasPositiveMinors (Matrix.of fun i j : Fin 3 =>
      (generalizedHyperFibonacci 2 2 2 1 (2 * n + i - j) : ℝ))) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ 2, ∀ (rows cols : Fin k → Fin 3),
      StrictMono rows → StrictMono cols →
        0 < ((Matrix.of fun i j : Fin 3 =>
          (generalizedHyperFibonacci 2 2 2 1 (n + i - j) : ℝ)).submatrix rows cols).det) :=
  hyperPLucas_toeplitz_hasPositiveMinors 2 (by decide) 1 (by decide)

/-- Negative boundary test: when `Δ = a^2 + p a b - b^2 < 0` (e.g. `(p, a, b) = (1, 0, 1)`,
`r = 1`), the even-indexed 3×3 Toeplitz matrix `T_{2n}` is NOT totally positive for any `n ≥ 1`:
its full 3×3 determinant is `-1 < 0`. -/
example (n : ℕ) (hn : 1 ≤ n) :
    ¬ Matrix.HasPositiveMinors (Matrix.of fun i j : Fin 3 =>
      (generalizedHyperFibonacci 1 0 1 1 (2 * n + i - j) : ℝ)) := by
  intro htp
  have hpos := htp 3 id id strictMono_id strictMono_id
  simp only [Matrix.submatrix_id_id] at hpos
  let T : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j =>
    generalizedHyperFibonacci 1 0 1 1 (2 * n + i - j)
  let H : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j =>
    generalizedHyperFibonacci 1 0 1 1 (2 * n - 2 + i + j)
  have hTH : T = H.submatrix id Fin.revPerm := by
    ext i j
    simp only [T, H, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Matrix.of_apply]
    congr 1; rw [Fin.val_rev]; omega
  have hrev : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 3)) = -1 := by decide
  have hTdet : T.det = -1 := by
    rw [hTH, Matrix.det_permute', hrev, generalizedHyperFibonacci_hankel_det]
    have hpow : (-1 : ℤ) ^ (2 * n - 2 + 1 + (1 + 3) / 2) = -1 := by
      have heq : 2 * n - 2 + 1 + (1 + 3) / 2 = 2 * n + 1 := by omega
      rw [heq, pow_succ, pow_mul]; norm_num
    rw [hpow]; norm_num
  have hmap : T.map (Int.castRingHom ℝ) = Matrix.of fun i j : Fin 3 =>
      (generalizedHyperFibonacci 1 0 1 1 (2 * n + i - j) : ℝ) := by ext i j; rfl
  have hdet_map := (Int.castRingHom ℝ).map_det T
  change (T.det : ℝ) = (T.map (Int.castRingHom ℝ)).det at hdet_map
  rw [← hmap, ← hdet_map, hTdet] at hpos
  norm_num at hpos

/-- Negative boundary test for `hasPositiveMinors_iff_initial_minors_pos`: a 2×2 matrix with all
1×1 initial minors positive (and even all entries positive) but 2×2 initial minor zero fails to be
totally positive. -/
example :
    ¬ Matrix.HasPositiveMinors (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro htp
  have h := htp 2 id id strictMono_id strictMono_id
  simp [Matrix.det_fin_two] at h

end MetaMathlibExt.TotallyPositiveInitialMinorsCompleteTest
