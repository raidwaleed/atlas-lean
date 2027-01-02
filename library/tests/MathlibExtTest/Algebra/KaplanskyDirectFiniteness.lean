/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.KaplanskyDirectFiniteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Artinian.Module

/-!
# Tests for the counterexample to Kaplansky's direct finiteness conjecture

The implication in the conjecture is proved for finite groups and for commutative groups, so the
counterexample has an infinite group which is not commutative. Its group algebra has zero divisors
and an idempotent different from zero and one.
-/

namespace MathlibExtTest.Algebra.KaplanskyDirectFiniteness

open MathlibExt.Algebra.KaplanskyDirectFinitenessWanted

universe u v

/-- The group algebra of a finite group over a field is directly finite. -/
theorem mul_eq_one_of_finite {K : Type u} {G : Type v} [Field K] [Group G] [Finite G]
    {a b : MonoidAlgebra K G} (h : a * b = 1) : b * a = 1 := by
  have : Module.Finite K (MonoidAlgebra K G) :=
    Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv K).symm
  have : IsArtinianRing (MonoidAlgebra K G) := IsArtinianRing.of_finite K _
  exact mul_eq_one_comm.1 h

/-- The instance of the conjecture for the symmetric group on three letters, which is not
commutative, over the field with two elements. -/
example (a b : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 3))) (h : a * b = 1) : b * a = 1 :=
  mul_eq_one_of_finite h

/-- The counterexample: an infinite group which is not commutative, and an element of its group
algebra which has a right inverse but not a two-sided one, in any two universes. -/
theorem exists_infinite_counterexample :
    ∃ (K : Type u) (_ : Field K) (G : Type v) (_ : Group G) (a b : MonoidAlgebra K G),
      Infinite G ∧ (∃ g h : G, g * h ≠ h * g) ∧ a * b = 1 ∧ b * a ≠ 1 := by
  by_contra hne
  refine conjecture_refuted.{u, v} ?_
  intro K _ G _ a b hab
  by_contra hba
  refine hne ⟨K, inferInstance, G, inferInstance, a, b, ?_, ?_, hab, hba⟩
  · exact not_finite_iff_infinite.1 fun _ => hba (mul_eq_one_of_finite hab)
  · by_contra hG
    push Not at hG
    let _ : CommGroup G := { ‹Group G› with mul_comm := hG }
    exact hba ((mul_comm b a).trans hab)

/-- The counterexample gives zero divisors and an idempotent different from zero and one. -/
example : ∃ (K : Type) (_ : Field K) (G : Type) (_ : Group G) (a p : MonoidAlgebra K G),
    Infinite G ∧ a ≠ 0 ∧ 1 - p ≠ 0 ∧ a * (1 - p) = 0 ∧ p * p = p ∧ p ≠ 0 := by
  obtain ⟨K, _, G, _, a, b, hG, -, hab, hba⟩ := exists_infinite_counterexample
  have ha : a ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((zero_mul b).symm.trans hab)
  refine ⟨K, inferInstance, G, inferInstance, a, b * a, hG, ha, sub_ne_zero.2 (Ne.symm hba),
    ?_, ?_, ?_⟩
  · rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]
  · rw [mul_assoc, ← mul_assoc a, hab, one_mul]
  · intro h
    apply ha
    rw [← one_mul a, ← hab, mul_assoc, h, mul_zero]

/-- The copies of the plane come with an odd prime, and with fewer points than the dimension
allows. -/
example : ∃ (l : ℕ) (V O : Type) (_ : Fintype V) (_ : Fintype O), Odd l ∧ l.Prime ∧
    Fintype.card V < Fintype.card O * l ^ 2 := by
  obtain ⟨K, _, _, _, l, hl, ζ, N, _, V, O, _, _, R, x, hodd, -, -, -, hcard⟩ :=
    exists_plane_copies_orthogonal
  exact ⟨l, V, O, inferInstance, inferInstance, hodd, hl.out, hcard⟩

/-- The conjecture fails in two different universes. -/
example : ¬ conjecture.{1, 2} := conjecture_refuted

end MathlibExtTest.Algebra.KaplanskyDirectFiniteness
