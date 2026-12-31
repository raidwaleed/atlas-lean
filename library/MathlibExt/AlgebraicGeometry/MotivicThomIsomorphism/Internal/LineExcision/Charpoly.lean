/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.LineExcision.CoordinateSpread
public import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# The characteristic polynomial of the coordinate, over the shrunk base

Let `A_K` be the generic fibre of an algebra `A` over a domain `B` with fraction field `K`, finite
and free over `K[X]` through `X ↦ q`. An element of `K` with a multiple by `b` in `B` comes from the
localization `B_b` (`mem_range_awayToFrac`); this gives characteristic polynomials with coefficients
over a shrunk base. A root of the characteristic polynomial of multiplication by `τ ∈ A` in a field
`L` over the base is the value of `τ` at a point of the fibre over `L`
(`not_isUnit_sub_of_charpoly_root`, `exists_maximal_of_charpoly_root`).
-/

set_option autoImplicit false

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Projection
open Polynomial

variable {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]

local notation "K" => FractionRing B
local notation "AK" => Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))

/- The map from `B` with a non-zero-divisor inverted to the total quotient ring. -/
@[expose] public noncomputable def awayToFrac {b : B} (hb : b ∈ nonZeroDivisors B) :
    Localization.Away b →+* K :=
  IsLocalization.lift (M := Submonoid.powers b) (g := algebraMap B K) fun y =>
    IsLocalization.map_units K (⟨y, (Submonoid.powers_le (P := nonZeroDivisors B)).2 hb y.2⟩ :
      nonZeroDivisors B)

public theorem awayToFrac_algebraMap {b : B} (hb : b ∈ nonZeroDivisors B) (r : B) :
    awayToFrac hb (algebraMap B (Localization.Away b) r) = algebraMap B K r :=
  IsLocalization.lift_eq _ _

/- An element of the total quotient ring whose multiple by `b` comes from `B` comes from `B_b`. -/
public theorem mem_range_awayToFrac {b : B} (hb : b ∈ nonZeroDivisors B) {a : K}
    (ha : IsLocalization.IsInteger B (b • a)) : a ∈ Set.range (awayToFrac hb) := by
  obtain ⟨r, hr⟩ := ha
  refine ⟨IsLocalization.mk' (Localization.Away b) r (⟨b, 1, pow_one b⟩ : Submonoid.powers b), ?_⟩
  rw [awayToFrac, IsLocalization.lift_mk'_spec, hr, Algebra.smul_def]

section Roots
open TensorProduct

/- **Roots of the characteristic polynomial are values at fibre points.** Let `A'` be finite and
free over `R'`, `τ ∈ A'`, and `z` a root in a field `L` over `R'` of the image of the characteristic
polynomial of multiplication by `τ`. Then `z - τ` is not a unit in `L ⊗[R'] A'`; so a maximal ideal
of `L ⊗[R'] A'` gives a point of the fibre over `L` where `τ` takes the value `z`. -/
private theorem not_isUnit_sub_of_charpoly_root {R' A' L : Type*} [CommRing R'] [CommRing A']
    [Algebra R' A'] [Module.Free R' A'] [Module.Finite R' A'] [Field L] [Algebra R' L] (τ : A')
    (z : L) (hz : ((LinearMap.charpoly (Algebra.lmul R' A' τ)).map (algebraMap R' L)).eval z = 0) :
    ¬ IsUnit (algebraMap L (L ⊗[R'] A') z - Algebra.TensorProduct.includeRight τ) := by
  intro hu
  set u := algebraMap L (L ⊗[R'] A') z - Algebra.TensorProduct.includeRight τ
  have hf : (Algebra.lmul R' A' τ).baseChange L =
      Algebra.lmul L (L ⊗[R'] A') (Algebra.TensorProduct.includeRight τ) := by
    ext x
    simp
  have h₁ : (LinearMap.charpoly (Algebra.lmul L (L ⊗[R'] A')
      (Algebra.TensorProduct.includeRight τ))).eval z = 0 := by
    rw [← hf, LinearMap.charpoly_baseChange]
    exact hz
  rw [LinearMap.eval_charpoly] at h₁
  have h₂ : algebraMap L (Module.End L (L ⊗[R'] A')) z -
      Algebra.lmul L (L ⊗[R'] A') (Algebra.TensorProduct.includeRight τ) =
      Algebra.lmul L (L ⊗[R'] A') u := by
    rw [map_sub, AlgHom.commutes]
  rw [h₂] at h₁
  have h₃ : IsUnit (LinearMap.det (Algebra.lmul L (L ⊗[R'] A') u)) :=
    (hu.map (Algebra.lmul L (L ⊗[R'] A'))).map LinearMap.det
  rw [h₁] at h₃
  exact not_isUnit_zero h₃

/- **A fibre point at a root of the characteristic polynomial**: a maximal ideal of `L ⊗[R'] A'`
containing `z - τ`. -/
public theorem exists_maximal_of_charpoly_root {R' A' L : Type*} [CommRing R'] [CommRing A']
    [Algebra R' A'] [Module.Free R' A'] [Module.Finite R' A'] [Field L] [Algebra R' L] (τ : A')
    (z : L) (hz : ((LinearMap.charpoly (Algebra.lmul R' A' τ)).map (algebraMap R' L)).eval z = 0) :
    ∃ m : Ideal (L ⊗[R'] A'), m.IsMaximal ∧
      algebraMap L (L ⊗[R'] A') z - Algebra.TensorProduct.includeRight τ ∈ m := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (fun h =>
    not_isUnit_sub_of_charpoly_root τ z hz (Ideal.span_singleton_eq_top.1 h))
  exact ⟨m, hm, hle (Ideal.mem_span_singleton_self _)⟩

end Roots

section Degree

/- A transcendental coordinate makes the generic fibre a faithful `K[X]`-module; with
`isDomain_localization`, `IsFractionRing.finrank_eq` then computes the degree of the coordinate at
the generic point. -/
public theorem faithfulSMul_of_transcendental {q : A} (hq : Transcendental K (algebraMap A AK q)) :
    letI : Algebra K[X] AK := (aeval (algebraMap A AK q)).toRingHom.toAlgebra
    FaithfulSMul K[X] AK := by
  let : Algebra K[X] AK := (aeval (algebraMap A AK q)).toRingHom.toAlgebra
  exact (faithfulSMul_iff_algebraMap_injective K[X] AK).2 (transcendental_iff_injective.1 hq)

end Degree

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Projection
