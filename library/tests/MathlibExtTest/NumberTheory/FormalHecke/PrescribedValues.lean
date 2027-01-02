/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FormalHecke.PrescribedValues
import Mathlib.Algebra.Ring.Prod

/-! # Mixed indices and freely chosen lifts of prime values -/

open FormalHecke MathlibExt

variable {A : Type*} [CommRing A]

-- At n = 3 the divided term for p = 2 vanishes, even though 3 / 2 = 1.
-- At n = 6 it contributes the coefficient at 3.
example (e α : ℕ → A) :
    ∃ a : ℕ → A, a 0 = 0 ∧ a 1 = 1 ∧ a 6 = α 2 * α 3 ∧
      a 12 + e 2 * α 3 = α 2 * a 6 := by
  obtain ⟨a, ⟨⟨h0, h⟩, hp⟩, _⟩ := (prescribed_prime_eigensystem.{_, 0} e).1 α
  refine ⟨a, h0, h.1, ?_, ?_⟩
  · simpa [hp 2 Nat.prime_two, hp 3 Nat.prime_three] using h.2 2 Nat.prime_two 3
  · simpa [hp 2 Nat.prime_two, hp 3 Nat.prime_three] using h.2 2 Nat.prime_two 6

-- The second component of every prime lift may be chosen independently.
example {R : Type*} [CommRing R] (e b : ℕ → A) (hb : b 0 = 0 ∧ IsEigensystem e b)
    (f c : ℕ → R) :
    ∃ a : ℕ → A × R, (a 0 = 0 ∧ IsEigensystem (fun n ↦ (e n, f n)) a) ∧
      (∀ p : ℕ, p.Prime → a p = (b p, c p)) ∧ Prod.fst ∘ a = b := by
  have hs : Function.Surjective (RingHom.fst A R) := fun x ↦ ⟨(x, 0), rfl⟩
  have h := (prescribed_prime_eigensystem (fun n ↦ (e n, f n))).2 (RingHom.fst A R) b hb
  exact (h.2 hs).2 (fun n ↦ (b n, c n)) fun _ _ ↦ rfl
