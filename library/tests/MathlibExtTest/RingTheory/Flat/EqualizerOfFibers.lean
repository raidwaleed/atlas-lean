/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Flat.EqualizerOfFibers
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Tests for `MathlibExt.RingTheory.Flat.EqualizerOfFibers`

Let `R` be any commutative ring. The pairs of elements of `R` with equal entries are the images of
the elements of `R`. The test deduces this from the same statement for the algebraically closed
fields over `R`.
-/

public section

open TensorProduct

universe u

example (R : Type u) [CommRing R] : Function.Bijective (algebraMap R
    (AlgHom.equalizer (Pi.evalAlgHom R (fun _ : Fin 2 ↦ R) 0)
      (Pi.evalAlgHom R (fun _ : Fin 2 ↦ R) 1))) := by
  refine Module.Flat.bijective_algebraMap_equalizer _ _ fun Ω _ _ _ ↦ ?_
  let e := Algebra.TensorProduct.piScalarRight R Ω Ω (Fin 2)
  have : Nontrivial (Ω ⊗[R] (Fin 2 → R)) := e.toEquiv.nontrivial
  have h (i : Fin 2) (z : Ω ⊗[R] (Fin 2 → R)) : e z i = Algebra.TensorProduct.rid R Ω Ω
      (Algebra.TensorProduct.map (AlgHom.id Ω Ω) (Pi.evalAlgHom R (fun _ : Fin 2 ↦ R) i) z) := by
    induction z with
    | add x y hx hy => rw [map_add, Pi.add_apply, hx, hy, map_add, map_add]
    | tmul c f => rfl
  refine ⟨(algebraMap Ω _).injective, fun ⟨z, hz⟩ ↦ ⟨e z 0, Subtype.ext (e.injective ?_)⟩⟩
  have h₁ : e z 1 = e z 0 := by rw [h, h, (AlgHom.mem_equalizer _ _ _).1 hz]
  change e (algebraMap Ω (Ω ⊗[R] (Fin 2 → R)) (e z 0)) = e z
  rw [AlgEquiv.commutes]
  funext i
  fin_cases i
  · rfl
  · exact h₁.symm
