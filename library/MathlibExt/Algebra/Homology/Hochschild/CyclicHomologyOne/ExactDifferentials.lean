/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.HomologyZero
public import MathlibExt.Algebra.Homology.Hochschild.KaehlerExactQuotient
public import MathlibExt.LinearAlgebra.TensorPower.Cyclic

/-!
# Degree-one tensor representatives modulo exact differentials

Over a commutative ground ring k, the range of the k-linear universal derivation
is the submodule of exact differentials in Ω_{A/k}. The degree-one tensor map
sends a ⊗ b to the class of a db in the quotient by this image. The representative
map is surjective and commutes with algebra homomorphisms.

Reference: J.-L. Loday, Cyclic Homology, Proposition 2.1.14.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace ModuleCat.Algebra.Hochschild

universe u v w

section Coordinates

variable (k : Type u) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A]

/-- The forward singleton tensor coordinates send the tail tensor to its entry. -/
lemma chainOneEquiv_tprod (a : A) (s : Fin 1 → A) :
    oneEquiv k A A (a ⊗ₜ[k] PiTensorProduct.tprod k s) = a ⊗ₜ[k] s 0 := by
  simp only [oneEquiv, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

end Coordinates

section Commutative

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Put C_n = A ⊗[k] A^{⊗n}, Ω_A = Ω_{A/k}, and let
d_A : A → Ω_A be the universal k-derivation.
Write Q_A = Ω_A / Im_k(d_A), the quotient as a k-module.
The k-linear tensor representative τ_A : C_1 → Q_A is
τ_A(a ⊗ b) = [a d_A b], under singleton tensor coordinates. -/
def cyclicOneRepresentative : A ⊗[k] TensorPower k 1 A →ₗ[k] KaehlerExactQuotient k A :=
  (kaehlerClass k A).comp
    (((KaehlerDifferential.D k A).tensorProductTo.restrictScalars k).comp
      (oneEquiv k A A).toLinearMap)

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Put C_n = A ⊗[k] A^{⊗n}, Ω_A = Ω_{A/k}, and let
d_A : A → Ω_A be the universal k-derivation.
Write Q_A = Ω_A / Im_k(d_A), the quotient as a k-module.
For a ∈ A and s : Fin 1 → A, the tensor representative
satisfies τ_A(a ⊗ tprod(s)) = [a d_A(s_0)]. -/
lemma cyclicOneRepresentative_tprod (a : A) (s : Fin 1 → A) :
    cyclicOneRepresentative k A (a ⊗ₜ[k] PiTensorProduct.tprod k s) =
      kaehlerClass k A (a • KaehlerDifferential.D k A (s 0)) := by
  change kaehlerClass k A ((KaehlerDifferential.D k A).tensorProductTo
    (oneEquiv k A A (a ⊗ₜ[k] PiTensorProduct.tprod k s))) = _
  rw [chainOneEquiv_tprod, Derivation.tensorProductTo_tmul]

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Put C_n = A ⊗[k] A^{⊗n}, Ω_A = Ω_{A/k}, and let
d_A : A → Ω_A be the universal k-derivation.
Write Q_A = Ω_A / Im_k(d_A), the quotient as a k-module.
The tensor representative τ_A : C_1 → Q_A is surjective.
Every class of a differential form has a degree-one tensor
representative, extended linearly from a ⊗ b ↦ [a db]. -/
lemma cyclicOneRepresentative_surjective : Function.Surjective (cyclicOneRepresentative k A) := by
  intro z
  obtain ⟨ω, hω⟩ :=
    Submodule.mkQ_surjective (LinearMap.range (KaehlerDifferential.D k A).toLinearMap) z
  obtain ⟨t, ht⟩ := KaehlerDifferential.tensorProductTo_surjective k A ω
  refine ⟨(oneEquiv k A A).symm t, ?_⟩
  change kaehlerClass k A ((KaehlerDifferential.D k A).tensorProductTo
    (oneEquiv k A A ((oneEquiv k A A).symm t))) = z
  rw [LinearEquiv.apply_symm_apply, ht]
  change (LinearMap.range (KaehlerDifferential.D k A).toLinearMap).mkQ ω = z
  exact hω

end Commutative

section AlgebraMaps

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
  {B : Type w} [CommRing B] [Algebra k B]

/-- Let k be commutative, A,B commutative unital k-algebras in
independent carrier universes, and f : A → B a unital k-algebra
homomorphism. Write Ω_A = Ω_{A/k}, Ω_B = Ω_{B/k}, and
Q_A = Ω_A / Im_k(d_A), Q_B = Ω_B / Im_k(d_B).
The tensor representatives satisfy
Q(f) τ_A = τ_B (f ⊗_k f)
in degree-one coordinates. Each coefficient and tail factor is mapped
by the same algebra homomorphism. -/
lemma cyclicOneRepresentative_naturality (f : A →ₐ[k] B) :
    (kaehlerExactMap f).comp (cyclicOneRepresentative k A) =
      (cyclicOneRepresentative k B).comp (TensorPower.consLevelMap f.toLinearMap 1) := by
  apply tensorPower_ext
  intro a s
  change kaehlerExactMap f (cyclicOneRepresentative k A
      (a ⊗ₜ[k] PiTensorProduct.tprod k s)) =
    cyclicOneRepresentative k B
      (TensorPower.consLevelMap f.toLinearMap 1 (a ⊗ₜ[k] PiTensorProduct.tprod k s))
  rw [cyclicOneRepresentative_tprod, kaehlerExactMap_class, kaehlerMap_smul, kaehlerMap_D]
  simp only [TensorPower.consLevelMap, TensorProduct.map_tmul, PiTensorProduct.map_tprod,
    cyclicOneRepresentative_tprod]
  rfl

end AlgebraMaps

end ModuleCat.Algebra.Hochschild
