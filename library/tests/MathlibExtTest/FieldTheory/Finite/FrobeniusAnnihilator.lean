/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Ring.GeomSum
import MathlibExt.FieldTheory.Finite.FrobeniusAnnihilator
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Frobenius annihilators
-/

namespace MathlibExtTest.FieldTheory.Finite.FrobeniusAnnihilator

open Polynomial Module FiniteField

variable (F : Type*) {E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
  [FiniteDimensional F E]

-- The value at `x` of a polynomial in the Frobenius map, and the span of the conjugates of `x`.
private noncomputable abbrev act (x : E) (f : F[X]) : E := f.sum fun i c => c • x ^ Nat.card F ^ i

private noncomputable abbrev conjSpan (x : E) : Submodule F E :=
  Submodule.span F (Set.range fun i : Fin (finrank F E) => x ^ Nat.card F ^ (i : ℕ))

-- The annihilator of `0` is `1`, and its conjugates span the zero space.
example : finrank F (conjSpan F (0 : E)) = 0 := by
  obtain ⟨m, ⟨hm, hann⟩, -⟩ := (existsUnique_frobeniusAnnihilator F (0 : E)).1
  obtain ⟨-, hrank, h0, -⟩ := (existsUnique_frobeniusAnnihilator F (0 : E)).2 m hm hann
  rw [hrank, h0 rfl, natDegree_one]

-- The annihilator of `1` is `X - 1`.
omit [Finite F] [FiniteDimensional F E] in
private theorem act_one (f : F[X]) : act F (1 : E) f = 0 ↔ X - C 1 ∣ f := by
  have h : act F (1 : E) f = algebraMap F E (f.eval 1) := by
    simp [act, eval_eq_sum, Polynomial.sum, Algebra.smul_def]
  rw [h, map_eq_zero, dvd_iff_isRoot, IsRoot.def]

example : finrank F (conjSpan F (1 : E)) = 1 := by
  rw [((existsUnique_frobeniusAnnihilator F (1 : E)).2 _ (monic_X_sub_C 1) (act_one F)).2.1,
    natDegree_X_sub_C]

-- A repeated root: in characteristic two `X ^ 2 - 1 = (X - 1) ^ 2`, and one factor `X - 1` remains.
example [CharP F 2] (hn : finrank F E = 2) : finrank F (E ⧸ conjSpan F (1 : E)) = 1 := by
  have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  refine (((existsUnique_frobeniusAnnihilator F (1 : E)).2 _ (monic_X_sub_C 1)
    (act_one F)).2.2.2 hn.ge).2 ⟨1, one_pow _, ?_⟩
  rw [hn, Units.val_one, C_1]
  linear_combination (1 - X) * h2

-- The annihilator of an element whose conjugates span `E` is `X ^ n - 1`.
example (x : E) (hx : conjSpan F x = ⊤) (f : F[X]) :
    act F x f = 0 ↔ X ^ finrank F E - 1 ∣ f := by
  obtain ⟨m, ⟨hm, hann⟩, -⟩ := (existsUnique_frobeniusAnnihilator F x).1
  obtain ⟨hdvd, hrank, -⟩ := (existsUnique_frobeniusAnnihilator F x).2 m hm hann
  have hdeg : (X ^ finrank F E - 1 : F[X]).natDegree ≤ m.natDegree := by
    rw [← hrank, show Submodule.span F _ = ⊤ from hx, finrank_top]
    exact (natDegree_X_pow_sub_C (1 : F)).le
  rw [eq_of_monic_of_dvd_of_natDegree_le hm (monic_X_pow_sub_one finrank_pos.ne') hdvd hdeg]
  exact hann f

-- An element with annihilator `1 + X + ⋯ + X ^ (n - 1)` has conjugates spanning a hyperplane.
example (x : E) (hn : 2 ≤ finrank F E)
    (hx : ∀ f, act F x f = 0 ↔ ∑ i ∈ Finset.range (finrank F E), X ^ i ∣ f) :
    finrank F (E ⧸ conjSpan F x) = 1 :=
  (((existsUnique_frobeniusAnnihilator F x).2 _ (monic_geom_sum_X (by omega)) hx).2.2.2 hn).2
    ⟨1, one_pow _, by rw [Units.val_one, C_1, geom_sum_mul]⟩

-- The Frobenius annihilator is not the minimal polynomial: over the field with two elements, a root
-- of `X ^ 2 + X + 1` has an annihilator that does not divide this polynomial.
example {E : Type*} [Field E] [Algebra (ZMod 2) E] [FiniteDimensional (ZMod 2) E] (t : E)
    (ht : t ^ 2 + t + 1 = 0) :
    ∃ m : (ZMod 2)[X], (m.Monic ∧ ∀ f, act (ZMod 2) t f = 0 ↔ m ∣ f) ∧ ¬m ∣ X ^ 2 + X + 1 := by
  obtain ⟨m, hm, -⟩ := (existsUnique_frobeniusAnnihilator (ZMod 2) t).1
  refine ⟨m, hm, fun h => ?_⟩
  have h0 : 0 = t + t ^ 2 + t ^ 4 := by
    have hd : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree < 3 := by compute_degree!
    have hs := sum_over_range' _ (f := fun i c => c • t ^ Nat.card (ZMod 2) ^ i)
      (fun _ => zero_smul _ _) 3 hd
    rw [(hm.2 _).2 h] at hs
    simpa [Finset.sum_range_succ, coeff_X, coeff_one, coeff_X_pow] using hs
  have h1 : t = 1 := by linear_combination -h0 - (t ^ 2 - t + 1) * ht
  have h2 : (2 : E) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  exact one_ne_zero (α := E) (by linear_combination ht - h2 - (t + 2) * h1)

end MathlibExtTest.FieldTheory.Finite.FrobeniusAnnihilator
