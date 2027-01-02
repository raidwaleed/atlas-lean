/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactors

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Completed place norm from isometric residue realizations

For a finite extension `E/K` and a factorization `D` of the tensor algebra over a field `F`,
the base-changed determinant norm equals the length-weighted product of local norms
(`tensorNorm`). When `F` is a complete normed field with isometric residue realizations, the norm
of the base-changed field norm equals the length-and-rank product of completion norms
(`completedPlaceNorm`).

Source: Yuan--Zhang, arXiv:2105.13587v9, Sections 3.4 and 5.3.1.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.FiniteAdelicTensorFactors

open MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactors
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Let `F` be a field, `A` a commutative local `F`-algebra, and `M` a simple `A`-module with
compatible `F`-module structure. Multiplication by `a` on `M` has `F`-determinant equal to the
norm of the residue class of `a`. -/
private theorem det_smul_simple (F A M : Type) [Field F] [CommRing A] [IsLocalRing A]
    [Algebra F A] [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]
    [IsSimpleModule A M] (a : A) :
    (Algebra.lsmul F F M a).det = Algebra.norm F (IsLocalRing.residue A a) := by
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp
    (inferInstance : IsSimpleModule A M)
  obtain rfl := IsLocalRing.eq_maximalIdeal hm
  let e' : M ≃ₗ[A] IsLocalRing.ResidueField A := e
  rw [Algebra.norm_apply, ← LinearMap.det_conj _ (e'.restrictScalars F)]
  congr 1
  apply LinearMap.ext
  intro y
  exact (e'.map_smul a _).trans (congrArg (a • ·) (e'.apply_symm_apply y))

/-- Let `F` be a field, `A` a commutative local `F`-algebra, and `M` an `A`-module of finite
length with a compatible `F`-module structure that is finite-dimensional. Multiplication by `a`
on `M` has `F`-determinant equal to the norm of the residue class of `a`, raised to the length
of `M`. -/
private theorem det_smul (F A M : Type) [Field F] [CommRing A] [IsLocalRing A] [Algebra F A]
    [AddCommGroup M] [Module A M] (hM : IsFiniteLength A M) (a : A) :
    ∀ [Module F M] [IsScalarTower F A M] [FiniteDimensional F M], (Algebra.lsmul F F M a).det =
      Algebra.norm F (IsLocalRing.residue A a) ^ (Module.length A M).toNat := by
  induction hM with
  | of_subsingleton => intros; simp [LinearMap.det_eq_one_of_subsingleton]
  | @of_simple_quotient M _ _ N _ hN ih =>
    intro _ _ _
    have : FiniteDimensional F N := inferInstanceAs (FiniteDimensional F (N.restrictScalars F))
    have hlen := Module.length_eq_add_of_exact N.subtype N.mkQ N.subtype_injective
      N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
    rw [Module.length_eq_one A (M ⧸ N)] at hlen
    rw [hlen, ENat.toNat_add (Module.length_ne_top_iff.mpr hN) ENat.one_ne_top, ENat.toNat_one,
      pow_succ, ← ih, ← det_smul_simple F A (M ⧸ N) a]
    exact LinearMap.det_eq_det_mul_det (N.restrictScalars F) (Algebra.lsmul F F M a)
      fun _ hy ↦ N.smul_mem a hy

/-- For a finite family of finite-dimensional commutative algebras over a field `F`, the norm of an
element of the product algebra is the product of the norms of its coordinates. The reindexing step
follows the proof of the private `norm_pi` in
`MathlibExt.NumberTheory.NumberField.Completion.FinitePlacesOverNormTrace`. -/
private theorem norm_pi (F : Type) [Field F] : ∀ {ι : Type} [Fintype ι]
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    [∀ i, FiniteDimensional F (A i)] (x : ∀ i, A i),
    Algebra.norm F x = ∏ i, Algebra.norm F (x i) := by
  apply Fintype.induction_empty_option
  · intro α β _ e ih A _ _ _ x
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [← Algebra.norm_eq_of_algEquiv (AlgEquiv.piCongrLeft F A e).symm x, ih]
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  · intro A _ _ _ x
    rw [Fintype.prod_empty, Algebra.norm_apply, LinearMap.det_eq_one_of_subsingleton]
  · intro ι _ ih A _ _ _ x
    have hmul : (LinearEquiv.piOptionEquivProd F).toLinearMap ∘ₗ Algebra.lmul F (∀ i, A i) x ∘ₗ
        (LinearEquiv.piOptionEquivProd F).symm.toLinearMap =
          (Algebra.lmul F (A none) (x none)).prodMap (Algebra.lmul F _ fun i ↦ x (some i)) := by
      ext y i <;> rfl
    rw [Algebra.norm_apply, ← LinearMap.det_conj _ (LinearEquiv.piOptionEquivProd F), hmul,
      LinearMap.det_prodMap, Fintype.prod_option, ← ih]
    rfl

/-- Let `F` be a complete normed field and `L` a normed field that is a finite-dimensional
`F`-algebra whose structure map preserves norms. An element of `L` of field norm `1` has norm at
least `1`. -/
private theorem one_le_norm (F L : Type) [NormedField F] [CompleteSpace F] [NormedField L]
    [Algebra F L] [FiniteDimensional F L] (hscalar : ∀ r : F, ‖algebraMap F L r‖ = ‖r‖) (x : L)
    (hx : Algebra.norm F x = 1) : 1 ≤ ‖x‖ := by
  by_contra! hlt
  let : NormedAlgebra F L :=
    { norm_smul_le := fun r y ↦ by rw [Algebra.smul_def, norm_mul, hscalar] }
  let b := Module.finBasis F L
  by_cases hF : ∃ r : F, r ≠ 0 ∧ ‖r‖ ≠ 1
  · -- The norm map is continuous, so the norms of the powers of `x` tend to `0`.
    let : NontriviallyNormedField F := NontriviallyNormedField.ofNormNeOne hF
    have hcont : Continuous (Algebra.norm F : L → F) := by
      simp_rw [funext (Algebra.norm_eq_matrix_det b)]
      exact (LinearMap.continuous_of_finiteDimensional
        (Algebra.leftMulMatrix b).toLinearMap).matrix_det
    have h := (hcont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt)
    simp [Function.comp_def, hx] at h
  · -- All scalars have norm at most `1`, so `L` is bounded, unlike the powers of `x⁻¹`.
    push Not at hF
    have hbound (y : L) : ‖y‖ ≤ ∑ i, ‖b i‖ := by
      rw [← b.sum_repr y]
      refine norm_sum_le_of_le _ fun i _ ↦ ?_
      rw [norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases hr : b.repr y i = 0
      · simp [hr]
      · exact (hF _ hr).le
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ i, ‖b i‖)
      ((one_lt_inv₀ (norm_pos_iff.mpr hx0)).mpr hlt)
    exact hn.not_ge (by simpa using hbound (x⁻¹ ^ n))

/-- Let `F` be a complete normed field and `L` a normed field that is a finite-dimensional
`F`-algebra whose structure map preserves norms. The norm of the field norm of `x` is the norm of
`x` raised to the degree of `L` over `F`. -/
private theorem norm_extension (F L : Type) [NormedField F] [CompleteSpace F]
    [NormedField L] [Algebra F L] [FiniteDimensional F L]
    (hscalar : ∀ r : F, ‖algebraMap F L r‖ = ‖r‖) (x : L) :
    ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F L := by
  by_cases hx : x = 0
  · simp [hx, Module.finrank_pos.ne']
  have hN : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  -- The quotient `z` of `x` to the degree by the field norm of `x` has field norm `1`.
  let z := x ^ Module.finrank F L * (algebraMap F L (Algebra.norm F x))⁻¹
  have hz : Algebra.norm F z = 1 := by simp [z, Algebra.norm_inv, Algebra.norm_algebraMap, hN]
  have h := one_le_norm F L hscalar z hz
  have h' := one_le_norm F L hscalar z⁻¹ (by rw [Algebra.norm_inv, hz, inv_one])
  rw [norm_inv, one_le_inv₀ (one_pos.trans_le h)] at h'
  have hz1 := h'.antisymm h
  rw [norm_mul, norm_pow, norm_inv, hscalar] at hz1
  exact ((mul_inv_eq_one₀ (norm_ne_zero_iff.mpr hN)).mp hz1).symm

/-- Determinant norm base change includes every nonreduced local factor. -/
public theorem tensorNorm (K E F : Type) [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [FiniteDimensional K E]
    (D : Factorization K E F) (a : E) :
    algebraMap K F (Algebra.norm K a) = factorNorm D a := by
  have hmul : Algebra.lmul F (F ⊗[K] E) (1 ⊗ₜ[K] a) =
      (Algebra.lmul K E a).baseChange F := by
    ext x
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  let e := Algebra.TensorProduct.commRight K F E
  have hTensor : algebraMap K F (Algebra.norm K a) =
      Algebra.norm F ((Algebra.TensorProduct.includeLeft : E →ₐ[K] CompletedTensor K E F) a) := by
    calc
      algebraMap K F (Algebra.norm K a) = Algebra.norm F (1 ⊗ₜ[K] a : F ⊗[K] E) := by
        rw [Algebra.norm_apply, Algebra.norm_apply, hmul, LinearMap.det_baseChange]
      _ = Algebra.norm F
          ((Algebra.TensorProduct.includeLeft : E →ₐ[K] CompletedTensor K E F) a) :=
        (Algebra.norm_eq_of_algEquiv e (1 ⊗ₜ[K] a)).symm
  rw [hTensor, ← Algebra.norm_eq_of_algEquiv D.decomposition, norm_pi]
  unfold factorNorm
  apply Finset.prod_congr rfl
  intro i _
  exact det_smul F (D.factor i) (D.factor i)
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) _

/-- Complete isometric residue realizations give the length-and-rank norm formula. -/
public theorem completedPlaceNorm (K E F : Type) [Field K] [Field E]
    [NormedField F] [CompleteSpace F] [Algebra K E] [Algebra K F]
    [FiniteDimensional K E] (D : Factorization K E F) (C : CompletionData D) (a : E) :
    ‖algebraMap K F (Algebra.norm K a)‖ = completedNorm D C a := by
  have hTensor : algebraMap K F (Algebra.norm K a) = factorNorm D a :=
    tensorNorm K E F D a
  rw [hTensor]
  unfold factorNorm completedNorm completionWeight
  rw [norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [norm_pow]
  have hInv : Algebra.norm F (completionMap D C i a) =
      Algebra.norm F (residueMap D i a) :=
    Algebra.norm_eq_of_algEquiv (C.comparison i) (residueMap D i a)
  rw [← hInv]
  rw [norm_extension F (C.completion i) (C.scalar_isometry i), ← pow_mul, mul_comm]
  rfl

end WantedExt.AlgebraicGeometry.FiniteAdelicTensorFactors
