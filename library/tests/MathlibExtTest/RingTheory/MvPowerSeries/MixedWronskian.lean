/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.MvPowerSeries.MixedWronskian

/-! # Generalized Wronskians with one row, mixed partials, and equal columns -/

open MvPowerSeries

variable {K : Type*} [Field K] {m n : ℕ}

example (α : (s : Fin 1) → {a : Fin (m + 1) → ℕ // ∑ i, a i ≤ s.val})
    (f : Fin 1 → MvPowerSeries (Fin (m + 1)) K) : generalizedWronskian α f = f 0 := by
  rw [generalizedWronskian_eq_det α f (fun _ => []) (fun s => Fin.elim0 s),
    Matrix.det_eq_elem_of_subsingleton (n := Fin 1) _ 0]
  rfl

-- In the last row, differentiate in variable 1 before variable 0.
example : generalizedWronskian (m := 1) (n := 2)
    (fun s => ⟨(![![0, 0], ![1, 0], ![1, 1]] : Fin 3 → Fin 2 → ℕ) s, by
      fin_cases s <;> decide⟩)
    (![1, X 0, X 0 * X 1] : Fin 3 → MvPowerSeries (Fin 2) K) = 1 := by
  rw [generalizedWronskian_eq_det _ _ ![[0], [1, 0]] (by decide), Matrix.det_fin_three]
  simp only [Matrix.of_apply, show (1 : Fin 3) = Fin.succ 0 from rfl,
    show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cases_zero, Fin.cases_succ]
  simp [Derivation.leibniz]

example (α : (s : Fin (n + 1)) → {a : Fin (m + 1) → ℕ // ∑ i, a i ≤ s.val})
    (f : Fin (n + 1) → MvPowerSeries (Fin (m + 1)) K) {i j : Fin (n + 1)}
    (hne : i ≠ j) (heq : f i = f j) : generalizedWronskian α f = 0 := by
  apply Matrix.det_zero_of_column_eq hne
  intro s
  simp only [Matrix.of_apply, heq]
