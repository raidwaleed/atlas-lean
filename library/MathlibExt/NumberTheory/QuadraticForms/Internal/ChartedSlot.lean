/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.IncidentMoves
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Verifying a move from a projective line

The numerator of a move need not be reduced modulo the prime. We check the kernel
condition by testing two-by-two minors against a row with one invertible entry.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

local notation "Vec3" => Fin 3 → ℤ

variable {ι : Type}

/- Every row of the move numerator is a multiple of the given row modulo the denominator. -/
def Arrow.annihilates (e : Arrow ι) (v : Vec3) : Prop :=
  ∃ j : Fin 3, IsCoprime e.p (v j) ∧
    ∀ k t : Fin 3, e.p ∣ v j * e.mat k t - e.mat k j * v t

/- A verified row condition implies that a vector satisfying the condition can cross. -/
theorem Arrow.annihilates.usable {e : Arrow ι} {v y : Vec3} (h : e.annihilates v)
    (hy : e.p ∣ v ⬝ᵥ y) : e.usable y := by
  obtain ⟨j, hj, hh⟩ := h
  intro k
  have hsum : e.p ∣ ∑ t, (v j * e.mat k t - e.mat k j * v t) * y t :=
    Finset.dvd_sum fun t _ => (hh k t).mul_right _
  have he : ∑ t, (v j * e.mat k t - e.mat k j * v t) * y t =
      v j * (e.mat *ᵥ y) k - e.mat k j * (v ⬝ᵥ y) := by
    simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [he] at hsum
  apply hj.dvd_of_dvd_mul_left
  have hm := dvd_add hsum (hy.mul_left (e.mat k j))
  rwa [sub_add_cancel] at hm

end NumberTheory.QuadraticForms.Internal.Neighbour
