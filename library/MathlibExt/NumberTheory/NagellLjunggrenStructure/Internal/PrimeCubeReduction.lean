/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeCode
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

open scoped NumberField
open NumberField Polynomial

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

-- Send the chosen generator to any specified primitive root in the residue field.
public lemma code_reduction {p : ℕ} [NeZero p] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hz : IsPrimitiveRoot ζ p)
    {k : Type*} [Field k] {ξ : k} (hξ : IsPrimitiveRoot ξ p) (a : Idx p) :
    ∃ φ : 𝓞 K →+* k, φ hz.toInteger = ξ ^ (a : ZMod p).val := by
  let y := ξ ^ (a : ZMod p).val
  have hy : IsPrimitiveRoot y p := hξ.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
  let b := hz.integralPowerBasis
  have hh : aeval y (minpoly ℤ b.gen) = 0 := by
    simp only [b, hz.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe]
    change aeval y (minpoly ℤ ζ) = 0
    rw [← cyclotomic_eq_minpoly hz (NeZero.pos p), aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hy.isRoot_cyclotomic (NeZero.pos p)
  obtain ⟨φ, hφ⟩ := (b.liftEquiv (S' := k)).surjective ⟨y, hh⟩
  refine ⟨φ.toRingHom, ?_⟩
  rw [← hz.integralPowerBasis_gen]
  exact congrArg Subtype.val hφ

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
