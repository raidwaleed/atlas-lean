/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Finiteness.Basic
import MathlibExt.RingTheory.Ideal.IteratedPowerImage

open IteratedPowerImage

-- A list of two generators gives the fourth powers of those same generators.
example {R : Type*} [CommRing R] [CharP R 2] [IsRegularRing R]
    (hfin : IsFFinite R 2 (CharP.cast_eq_zero R 2)) (u : Fin 2 → R) :
    Ideal.span ((fun x : R => x ^ 4) '' (Ideal.span (Set.range u) : Set R)) =
      Ideal.span (Set.range fun i => u i ^ 4) :=
  (generators_and_iteration 2 (CharP.cast_eq_zero R 2) inferInstance hfin
    (Ideal.span (Set.range u)) 2 1 (by decide) le_rfl).1 2 u rfl

-- The empty list presents the zero ideal of the two-element field.
example : Ideal.span ((fun x : ZMod 2 => x ^ 2) '' ((⊥ : Ideal (ZMod 2)) : Set (ZMod 2))) = ⊥ := by
  have hfin : IsFFinite (ZMod 2) 2 (ZMod.natCast_self 2) :=
    RingHom.Finite.of_surjective _ fun x => ⟨x, ZMod.pow_card x⟩
  have h := (generators_and_iteration 2 (ZMod.natCast_self 2) inferInstance hfin ⊥ 1 1
    le_rfl le_rfl).1 0 Fin.elim0 (by rw [Set.range_eq_empty, Ideal.span_empty])
  rwa [Set.range_eq_empty, Ideal.span_empty] at h

-- Iteration needs no chosen presentation and still applies to the zero ring.
example (J : Ideal PUnit.{1}) :
    let bracket (q : ℕ) (I : Ideal PUnit.{1}) :=
      Ideal.span ((fun x : PUnit.{1} => x ^ q) '' (I : Set PUnit.{1}))
    bracket 4 (bracket 2 J) = bracket 8 J := by
  have hreg : IsRegularRing PUnit.{1} := by
    rw [isRegularRing_iff]
    intro I hI
    exact (hI.ne_top (Subsingleton.elim _ _)).elim
  have hfin : IsFFinite PUnit.{1} 2 (Subsingleton.elim _ _) :=
    RingHom.Finite.of_surjective _ fun x => ⟨x, Subsingleton.elim _ _⟩
  exact (generators_and_iteration 2 (Subsingleton.elim _ _) hreg hfin J 1 2 le_rfl (by decide)).2
