/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.RootSlice

/-!
# Common zeros for Mathlib's polynomial Galois action

Specialize to Mathlib's chosen embedding and check the zero auxiliary polynomial separately.
-/

open Polynomial MathlibExt.FieldTheory.RootSlice

namespace MathlibExtTest.FieldTheory.RootSlice

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

example (f : F[X]) (hf : f ≠ 0) [hE : Fact ((f.map (algebraMap F E)).Splits)]
    (σ : f.Gal) (p : F[X]) (x : f.rootSet E) (hx : aeval x.val p = 0) :
    aeval (σ • x).val p = 0 := by
  let ι := IsScalarTower.toAlgHom F f.SplittingField E
  let e := Gal.rootsEquivRootsAux f E
  obtain ⟨hact, hp⟩ := (transport_common_zeros F f hf f.SplittingField E hE.out ι).2 σ
  have hz : ι (e.symm x).val = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have h := ((hp p).1 x).mpr hx
  rw [hact x _ hz] at h
  rw [Gal.smul_def]
  exact h

example (f : F[X]) (hf : f ≠ 0) (S : Type*) [Field S] [Algebra F S] [IsSplittingField F S f]
    (hE : (f.map (algebraMap F E)).Splits) (ι : S →ₐ[F] E) (σ : S ≃ₐ[F] S) :
    embeddedRootAction f (IsSplittingField.splits S f) ι σ '' Set.univ = Set.univ := by
  simpa only [map_zero, Set.ofPred_true] using
    (((transport_common_zeros F f hf S E hE ι).2 σ).2 0).2

end MathlibExtTest.FieldTheory.RootSlice
