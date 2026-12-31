/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import MathlibExt.AlgebraicGeometry.ScalarExtension.Idempotents

/-! # Scalar extension of dual numbers and of fields -/

open MathlibExt
open scoped DualNumber TensorProduct

universe u

variable {k : Type u} [Field k] [IsSepClosed k]

-- The algebra has a nonzero square-zero element and the extension is transcendental.
example : (ε : k[ε]) ≠ 0 ∧ (ε : k[ε]) ^ 2 = 0 ∧ Transcendental k (RatFunc.X : RatFunc k) := by
  refine ⟨fun h => ?_, DualNumber.eps_pow_two, RatFunc.transcendental_X⟩
  simpa using congrArg TrivSqZeroExt.snd h

example (e : k[ε] ⊗[k] RatFunc k) (he : e * e = e) :
    ∃! a : k[ε], a * a = a ∧ a ⊗ₜ[k] (1 : RatFunc k) = e := by
  have h := idempotents_descend_separably_closed (k := k) (A := k[ε]) (RatFunc k)
  obtain ⟨a, ha, rfl⟩ := h.surjOn he
  exact ⟨a, ⟨ha, rfl⟩, fun b hb => h.injOn hb.1 ha hb.2⟩

example : ConnectedSpace (PrimeSpectrum (RatFunc k ⊗[k] RatFunc k)) :=
  (connected_spec_after_field_extension (k := k) (A := k)).2 (RatFunc k) (RatFunc k)

-- The empty spectrum is not connected.
example {A : Type u} [CommRing A] [Algebra k A] [Subsingleton A] :
    ¬ ∀ (L : Type u) [Field L] [Algebra k L], ConnectedSpace (PrimeSpectrum (A ⊗[k] L)) := by
  intro h
  have hc := (connected_spec_after_field_extension (k := k) (A := A)).1.mp h
  exact not_nontrivial A (PrimeSpectrum.nonempty_iff_nontrivial.mp hc.toNonempty)
