/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The actual Hilbert sum of C-star representations

Every coordinate is an original nonunital star homomorphism on its original
complete complex Hilbert space. The bounded diagonal operator is the stock
lp.mapCLM on the same actual lp H2 carrier; its uniform coefficient bound is
`‖ρᵢ(a)‖ ≤ √‖star a * a‖`, which holds for every star homomorphism from a
complete normed complex algebra with a star operation into a C-star algebra
(the spectrum of `ρᵢ(star a * a)` lies in the quasispectrum of `star a * a`,
and the C-star identity holds in the target). The source therefore need not
be a C-star algebra: it is a complete normed complex algebra with a bare
`Star`, and the classical construction for C-star algebras is the special case
in which the source is a C-star algebra. Completeness of the source is kept:
without it the coordinate norms need not be uniformly bounded. The original
map laws and adjoint identity construct the actual direct-sum representation.

This strict constructor is needed by the original cyclic/zero-complement
decomposition and normal multiplication-operator statements. No chosen
diagonal operator, model, uniform-bound certificate, countability, unit,
nonzero or nondegeneracy premise is added. Empty indices and zero Hilbert
spaces retain their actual canonical sums and maps.

The coordinate construction and adjoint proof are by @toskua.
The earlier fixed-coefficient `repOp` / `repHom` specialization is in
`MathlibExt/Analysis/CStarAlgebra/Landmark.lean`; its author credit is retained.
The shared nonunital core supports the original unital source through the
unital adapter below, whose only additional laws are preservation of one and
of the scalar algebra map. Both variants keep the same actual lp H2 carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace NonUnitalStarAlgHom

universe uA uB uI uH

/-- A star homomorphism from a complete normed complex algebra with a star operation into a
C*-algebra satisfies `‖φ a‖ ≤ √‖star a * a‖`. -/
private theorem norm_apply_le_sqrt_norm_star_mul_self {A : Type uA} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] [Star A]
    {B : Type uB} [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) (a : A) :
    ‖φ a‖ ≤ Real.sqrt ‖star a * a‖ := by
  set s := star a * a
  have hs : IsSelfAdjoint (φ s) := by
    simp only [s, map_mul, map_star]
    exact IsSelfAdjoint.star_mul_self _
  have hb' : IsSelfAdjoint ((φ s : B) : Unitization ℂ B) := by
    rw [IsSelfAdjoint, ← Unitization.inr_star, hs.star_eq]
  have key : ‖φ s‖₊ ≤ ‖s‖₊ := by
    have h2 : spectralRadius ℂ ((φ s : B) : Unitization ℂ B) ≤ (‖s‖₊ : ENNReal) := by
      refine iSup₂_le fun k hk => ?_
      rw [Unitization.quasispectrum_inr_eq ℂ ℂ] at hk
      have hk' := NonUnitalAlgHom.quasispectrum_apply_subset φ s hk
      have := quasispectrum.norm_le_norm_of_mem hk'
      exact ENNReal.coe_le_coe.2 (by exact_mod_cast this)
    rw [hb'.spectralRadius_eq_nnNorm, Unitization.nnNorm_inr] at h2
    exact_mod_cast h2
  have key' : ‖φ s‖ ≤ ‖s‖ := by exact_mod_cast key
  have hsq : ‖φ a‖ * ‖φ a‖ = ‖φ s‖ := by
    simp only [s, map_mul, map_star]
    exact (CStarRing.norm_star_mul_self).symm
  rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _), sq, hsq]
  exact key'

variable {A : Type uA} [NonUnitalNormedRing A] [NormedSpace ℂ A]
variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] [Star A]
variable {I : Type uI} {H : I → Type uH}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- **Operator on the Hilbert direct sum.** Let `A` be a complete normed nonunital complex algebra
with a star operation (a nonunital complex C*-algebra is the special case of the classical
construction) and let `(Hᵢ)ᵢ∈I` be an arbitrary family of complete complex Hilbert spaces. Let
`ρᵢ : A → B(Hᵢ)` be nonunital complex star homomorphisms. For `a ∈ A`, the bounded operator on
`⨁₂ Hᵢ` sends `(xᵢ)` to `(ρᵢ(a)(xᵢ))`. -/
def hilbertSumOperator (ρ : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i)) (a : A) :
    lp H 2 →L[ℂ] lp H 2 :=
  lp.mapCLM 2 (fun i => ρ i a) (K := Real.sqrt ‖star a * a‖) (Real.sqrt_nonneg _)
    (fun i => by exact norm_apply_le_sqrt_norm_star_mul_self (ρ i) a)

/-- **Coordinates of the Hilbert-sum operator.** Let `A` be a complete normed nonunital complex
algebra with a star operation (a nonunital complex C*-algebra is the special case) and let
`(Hᵢ)ᵢ∈I` be an arbitrary family of complete complex Hilbert spaces. Let `ρᵢ : A → B(Hᵢ)` be
nonunital complex star homomorphisms. For `a ∈ A` and `x ∈ ⨁₂ Hᵢ`, its `i` coordinate is
`ρᵢ(a)(xᵢ)`. -/
@[simp]
theorem hilbertSumOperator_apply (ρ : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i))
    (a : A) (x : lp H 2) (i : I) :
    hilbertSumOperator ρ a x i = ρ i a (x i) := rfl

omit [∀ i, CompleteSpace (H i)] in
private theorem hilbertSumOperator_ext
    (T S : lp H 2 →L[ℂ] lp H 2)
    (h : ∀ (x : lp H 2) (i : I), T x i = S x i) : T = S :=
  ContinuousLinearMap.ext fun x => lp.ext (funext fun i => h x i)

/-- **Hilbert direct sum of representations.** Let `A` be a complete normed nonunital complex
algebra with a star operation (a nonunital complex C*-algebra is the special case of the classical
construction) and let `(Hᵢ)ᵢ∈I` be an arbitrary family of complete complex Hilbert spaces. Let
`ρᵢ : A → B(Hᵢ)` be nonunital complex star homomorphisms. The coordinatewise action defines a
representation on the ℓ² Hilbert direct sum of the `Hᵢ`, with its Hilbert norm. -/
def hilbertDirectSum (ρ : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i)) :
    A →⋆ₙₐ[ℂ] (lp H 2 →L[ℂ] lp H 2) where
  toFun := hilbertSumOperator ρ
  map_zero' := by
    apply hilbertSumOperator_ext
    intro x i
    simp [hilbertSumOperator_apply]
  map_add' := by
    intro a b
    apply hilbertSumOperator_ext
    intro x i
    simp [hilbertSumOperator_apply]
  map_mul' := by
    intro a b
    apply hilbertSumOperator_ext
    intro x i
    simp [hilbertSumOperator_apply]
  map_smul' := by
    intro c a
    apply hilbertSumOperator_ext
    intro x i
    simp [hilbertSumOperator_apply]
  map_star' := by
    intro a
    change hilbertSumOperator ρ (star a) = star (hilbertSumOperator ρ a)
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr ?_
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun i => ?_
    rw [hilbertSumOperator_apply, hilbertSumOperator_apply]
    have hstar : ρ i (star a) = ContinuousLinearMap.adjoint (ρ i a) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact map_star (ρ i) a
    rw [hstar]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _

/-- **Coordinates of the Hilbert-sum representation.** Let `A` be a complete normed nonunital
complex algebra with a star operation (a nonunital complex C*-algebra is the special case) and let
`(Hᵢ)ᵢ∈I` be an arbitrary family of complete complex Hilbert spaces. Let `ρᵢ : A → B(Hᵢ)` be
nonunital complex star homomorphisms. For `a ∈ A`, `x ∈ ⨁₂ Hᵢ`, and `i ∈ I`, the direct-sum
representation has coordinate `ρᵢ(a)(xᵢ)`. -/
@[simp]
theorem hilbertDirectSum_apply (ρ : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i))
    (a : A) (x : lp H 2) (i : I) :
    hilbertDirectSum ρ a x i = ρ i a (x i) := rfl

end NonUnitalStarAlgHom

namespace StarAlgHom

universe uA uI uH

variable {A : Type uA} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Star A]
variable {I : Type uI} {H : I → Type uH}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- **Hilbert direct sum of representations.** Let `A` be a complete normed unital complex algebra
with a star operation (a unital complex C*-algebra is the special case of the classical
construction) and let `(Hᵢ)ᵢ∈I` be an arbitrary family of complete complex Hilbert spaces. Let
`ρᵢ : A → B(Hᵢ)` be unital complex star homomorphisms. The coordinatewise action defines a
representation on the ℓ² Hilbert direct sum of the `Hᵢ`, with its Hilbert norm. -/
def hilbertDirectSum (ρ : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) :
    A →⋆ₐ[ℂ] (lp H 2 →L[ℂ] lp H 2) where
  __ := NonUnitalStarAlgHom.hilbertDirectSum (fun i => (ρ i).toNonUnitalStarAlgHom)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change ρ i (1 : A) (x i) = x i
    rw [map_one, one_apply_eq_self]
  commutes' := by
    intro c
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change ρ i (algebraMap ℂ A c) (x i) =
      (algebraMap ℂ (lp H 2 →L[ℂ] lp H 2) c x) i
    rw [AlgHomClass.commutes (ρ i) c]
    simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      lp.coeFn_smul, Pi.smul_apply]

/-- **Coordinates of the Hilbert-sum representation.** Let `A` be a complete normed unital complex
algebra with a star operation (a unital complex C*-algebra is the special case) and let `(Hᵢ)ᵢ∈I`
be an arbitrary family of complete complex Hilbert spaces. Let `ρᵢ : A → B(Hᵢ)` be unital complex
star homomorphisms. For `a ∈ A`, `x ∈ ⨁₂ Hᵢ`, and `i ∈ I`, the direct-sum representation has
coordinate `ρᵢ(a)(xᵢ)`. -/
@[simp]
theorem hilbertDirectSum_apply (ρ : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i))
    (a : A) (x : lp H 2) (i : I) :
    hilbertDirectSum ρ a x i = ρ i a (x i) := rfl

end StarAlgHom

end
