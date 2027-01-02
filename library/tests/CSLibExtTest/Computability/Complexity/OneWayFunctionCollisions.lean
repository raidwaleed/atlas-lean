/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.OneWayFunctionCollisions

/-!
# Tests for the output collision probability of one-way functions

* For every family `f` and every length `n`, the output collision probability equals the success
  probability of the inverter that outputs its `n` coins.
* For every one-way family `f`, the output collision probability is negligible.
* The constant family, with every output empty, has output collision probability `1` at every
  length, which is not negligible; so the one-wayness hypothesis cannot be dropped.
-/

namespace CSLibExtTest.Computability.Complexity.OneWayFunctionCollisions

open Cslib.Complexity.Classes

example (f : (n : ℕ) → (Fin n → Bool) → List Bool) (n : ℕ) :
    outputCollisionProb f n = invertSucc f (fun t => t.2.2) n n :=
  (outputCollisionProb_eq_invertSucc_and_negligible f).1 n

example (f : (n : ℕ) → (Fin n → Bool) → List Bool) (hf : IsOneWayFunction f) :
    Negligible (outputCollisionProb f) :=
  (outputCollisionProb_eq_invertSucc_and_negligible f).2 hf

-- The constant family collides on every pair of inputs.
private theorem outputCollisionProb_const (n : ℕ) :
    outputCollisionProb (fun _ _ => []) n = 1 := by
  have hset : {p : (Fin n → Bool) × (Fin n → Bool) |
      (fun (m : ℕ) (_ : Fin m → Bool) => ([] : List Bool)) n p.1 =
        (fun (m : ℕ) (_ : Fin m → Bool) => ([] : List Bool)) n p.2} = Set.univ := by
    ext p
    simp
  rw [outputCollisionProb, hset, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [pow_mul, sq, mul_pow]
  exact div_self (by positivity)

-- Without one-wayness the conclusion fails: the output collision probability of the constant family
-- is not negligible.
example : ¬ Negligible (outputCollisionProb (fun _ _ => [])) := by
  intro h
  obtain ⟨N, hN⟩ := h 1
  have h2 := hN (N + 2) (by omega)
  rw [outputCollisionProb_const] at h2
  have hpos : (0 : ℚ) < ((N + 2 : ℕ) : ℚ) := by positivity
  rw [pow_one, le_div_iff₀ hpos, one_mul] at h2
  have : ((N + 2 : ℕ) : ℚ) ≥ 2 := by push_cast; linarith [(N.cast_nonneg : (0 : ℚ) ≤ N)]
  linarith

end CSLibExtTest.Computability.Complexity.OneWayFunctionCollisions
