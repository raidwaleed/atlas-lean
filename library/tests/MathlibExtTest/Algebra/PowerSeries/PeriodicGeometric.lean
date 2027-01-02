/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.PowerSeries.PeriodicGeometric

open MathlibExt PowerSeries
open scoped Polynomial

variable {K : Type*} [Field K]

-- With period one and no exceptions the correction must vanish.
example (a : K) (b : Kˣ) :
    PowerSeries.mk (fun n ↦ a * (b : K) ^ n) = C a * Ring.inverse (1 - C (b : K) * X) := by
  obtain ⟨T, hT, hS⟩ := (periodic_geometric_correction (PowerSeries.mk (fun n ↦ a * (b : K) ^ n))
    1 (fun _ ↦ a) (fun _ ↦ b) ∅ le_rfl).1.mp (by
      intro k i _
      simp [Fin.eq_zero i])
  have ht : T = 0 := by simpa using hT
  simpa [ht, Fin.sum_univ_one] using hS

-- Both amplitudes vanish. The support can be a proper subset of a noninitial exceptional set.
example (c : K) :
    ∃! T : K[X], T.support ⊆ ({1, 4} : Finset ℕ) ∧ C c * X = (T : PowerSeries K) := by
  have h := periodic_geometric_correction (C c * X) 2 (fun _ ↦ 0) (fun _ ↦ 1) {1, 4} (by decide)
  have ht := h.2 (by
    intro k i hk
    have hne : k * 2 + i.val ≠ 1 := fun he ↦ hk (by simp [he])
    simp [coeff_C_mul, coeff_X, hne])
  simpa using ht.1

-- Recover the coefficients directly from a representation, without assuming uniqueness.
example (a : K) (b : Kˣ) (k : ℕ) :
    coeff k (C a * Ring.inverse (1 - C (b : K) * X)) = a * (b : K) ^ k := by
  have h := periodic_geometric_correction (C a * Ring.inverse (1 - C (b : K) * X))
    1 (fun _ ↦ a) (fun _ ↦ b) ∅ le_rfl
  simpa using h.1.mpr ⟨0, by simp⟩ k 0 (by simp)
