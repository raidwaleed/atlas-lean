/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_HopfAlgebra_canMap_surjective_of_surjective.lean`,
`P2M/Sol/S_HopfAlgebra_canMap_surjective_of_surjective.lean`,
`Theorems/Thm_HopfAlgebra_isHopfGalois_of_surjective.lean`,
`P2M/Sol/S_HopfAlgebra_isHopfGalois_of_surjective.lean`,
`Theorems/Thm_HopfAlgebra_finite_projective_hopfKer_of_surjective.lean`, and
`P2M/Sol/S_HopfAlgebra_finite_projective_hopfKer_of_surjective.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.HopfKer
public import MathlibExt.RingTheory.HopfAlgebra.LeftIntegral
public import Mathlib.Algebra.Module.Projective

/-!
# Surjections onto finite free Hopf algebras are Hopf-Galois

For a surjective bialgebra map `π : A →ₐc[R] B` out of a commutative Hopf algebra, the
canonical map `HopfAlgebra.canMap π` is surjective. When moreover `B` is a finite free
commutative Hopf algebra, left integrals on `B` give a dual-basis formula over the Hopf
kernel; it shows that `π` is Hopf-Galois and that `A` is a finite projective module over
`HopfAlgebra.hopfKer π`.
-/

@[expose] public section

open scoped TensorProduct
open HopfAlgebra Coalgebra

universe u v w

namespace HopfAlgebra

section Surjective

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [HopfAlgebra R A]
  {B : Type w} [CommRing B] [Bialgebra R B] (π : A →ₐc[R] B)

/-- For a map `π : A → B` from a commutative Hopf algebra to a commutative bialgebra over a
commutative ring `R`, the canonical algebra map sends `∑ S(a₁) ⊗ a₂` to `1 ⊗ π a'`, where
`Δ a' = ∑ a₁ ⊗ a₂` and `S` is the antipode of `A`. -/
private theorem canAlgHom_antipode_comul (a' : A) :
    canAlgHom π ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul a'))
      = (1 : A) ⊗ₜ[R] π a' := by
  let Φ : (A ⊗[R] A) ⊗[R] A →ₗ[R] A ⊗[R] B := TensorProduct.map
    (LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).rTensor A) (π : A →ₐ[R] B).toLinearMap
  have h : (canAlgHom π).toLinearMap ∘ₗ (HopfAlgebra.antipode R).rTensor A
      = Φ ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ Coalgebra.comul.lTensor A :=
    TensorProduct.ext' fun u v => by
      simp [Φ, coaction_apply, ← (ℛ R v).eq, TensorProduct.tmul_sum, Finset.mul_sum]
  have h' := LinearMap.congr_fun h (Coalgebra.comul a')
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← Coalgebra.coassoc_apply,
    LinearEquiv.symm_apply_apply] at h'
  refine h'.trans ?_
  rw [← LinearMap.comp_apply, LinearMap.map_comp_rTensor, LinearMap.comp_assoc,
    HopfAlgebra.mul_antipode_rTensor_comul, ← LinearMap.map_comp_rTensor, LinearMap.comp_apply,
    Coalgebra.rTensor_counit_comul]
  simp

/-- **The canonical map of a surjection is surjective.** Let `R` be a commutative ring, `A` a
commutative Hopf algebra over `R` and `B` a commutative bialgebra over `R`. For a surjective
bialgebra map `π : A →ₐc[R] B`, the canonical map `HopfAlgebra.canMap π : A ⊗[R] A → A ⊗[R] B`,
`a ⊗ a' ↦ (a ⊗ 1) * coaction π a'`, is surjective. -/
theorem canMap_surjective_of_surjective (hπ : Function.Surjective π) :
    Function.Surjective (canMap π) := fun z => by
  induction z with
  | tmul a c =>
      obtain ⟨a', ha'⟩ := hπ c
      exact ⟨(a ⊗ₜ[R] (1 : A)) *
          ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul a')), by
        rw [canMap_apply, _root_.map_mul, ← canMap_apply π (a ⊗ₜ[R] 1), canMap_tmul_one,
          canAlgHom_antipode_comul, ha', Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]⟩
  | add y z hy hz =>
      obtain ⟨py, hy⟩ := hy; obtain ⟨pz, hz⟩ := hz
      exact ⟨py + pz, by rw [map_add, hy, hz]⟩

end Surjective

end HopfAlgebra

namespace HopfAlgebra.HopfGaloisAux

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [HopfAlgebra R A]
variable {B : Type w} [CommRing B] [HopfAlgebra R B]
variable (π : A →ₐc[R] B)

/-- For a linear form `φ` on `B`, the `A`-linear map `A ⊗[R] B → A`, `a ⊗ b ↦ φ b • a`. -/
private noncomputable def G (φ : Module.Dual R B) : A ⊗[R] B →ₗ[A] A :=
  (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap ∘ₗ φ.baseChange A

/-- For a linear form `φ` on `B`, the map `G φ` sends `x ⊗ b` to `φ b • x`. -/
@[local simp] private theorem G_tmul (φ : Module.Dual R B) (x : A) (b : B) :
    G φ (x ⊗ₜ[R] b) = φ b • x := by
  simp [G]

/-- For a linear form `φ` on `B`, the map `G φ` sends `(c ⊗ 1) * w` to `c * G φ w`. -/
private theorem G_includeLeft_mul (φ : Module.Dual R B) (c : A) (w : A ⊗[R] B) :
    G φ ((c ⊗ₜ[R] (1 : B)) * w) = c * G φ w :=
  (congrArg (G φ) (Algebra.smul_def c w).symm).trans (map_smul _ c w)

/-- Let `π : A → B` be a map of commutative Hopf algebras over a commutative ring `R` and `φ` a
linear form on `B` with `(id ⊗ φ) (Δ b) = φ b • 1` for every `b : B`. Then `(id ⊗ φ)` of the
coaction of any `a : A` lies in the Hopf kernel of `π`. -/
private theorem G_coaction_mem_hopfKer (φ : Module.Dual R B)
    (hφ : ∀ b : B, TensorProduct.rid R B (φ.lTensor B (Coalgebra.comul b)) = φ b • (1 : B))
    (a : A) : G φ (coaction π a) ∈ hopfKer π := by
  rw [mem_hopfKer_iff]
  set 𝓡 := ℛ R a
  let ψ : A ⊗[R] A →ₗ[R] B := (TensorProduct.rid R B).toLinearMap ∘ₗ φ.lTensor B ∘ₗ
    TensorProduct.map (CoalgHomClass.toCoalgHom π : A →ₗc[R] B).toLinearMap (CoalgHomClass.toCoalgHom π : A →ₗc[R] B).toLinearMap
  have hψ (y z : A) : ψ (y ⊗ₜ[R] z) = φ (π z) • π y := by simp [ψ]; congr! <;> simp [eq_comm]
  have hc (c : A) : ∑ i ∈ (ℛ R c).index, φ (π ((ℛ R c).right i)) • π ((ℛ R c).left i)
      = φ (π c) • 1 := by
    rw [← hφ, ← CoalgHomClass.map_comp_comul_apply, ← (ℛ R c).eq]
    simp
  have key := congr(ψ.lTensor A
    $(sum_tmul_tmul_eq 𝓡 (fun i => ℛ R (𝓡.left i)) (fun i => ℛ R (𝓡.right i))))
  simp only [map_sum, LinearMap.lTensor_tmul, hψ, ← TensorProduct.tmul_sum, hc] at key
  simpa [HopfKerHopf.coaction_repr π 𝓡, HopfKerHopf.coaction_repr π (ℛ R (𝓡.left _)),
    Finset.smul_sum, TensorProduct.sum_tmul, TensorProduct.smul_tmul'] using key

/-- **Dual basis over the Hopf kernel.** Let `π : A → B` be a surjective map of commutative Hopf
algebras over a commutative ring `R`, with `B` finite and free over `R`. There are finitely many
`x i`, `y i` in `A` and linear forms `φ i` on `B` such that `(id ⊗ φ i)` of every coaction lies
in the Hopf kernel of `π`, and every `a : A` is the sum of the products of `x i` with
`(id ⊗ φ i)` of the coaction of `y i * a`. -/
private theorem exists_dualBasis [Module.Finite R B] [Module.Free R B]
    (hπ : Function.Surjective π) :
    ∃ (ι : Type v) (_ : Fintype ι) (x y : ι → A) (φ : ι → Module.Dual R B),
      (∀ i a, G (φ i) (coaction π a) ∈ hopfKer π) ∧
        ∀ a, ∑ i, x i * G (φ i) (coaction π (y i * a)) = a := by
  obtain ⟨n, Λ, u, hΛ, hu⟩ := exists_leftIntegral_sum_apply_mul_eq_counit (R := R) (B := B)
  choose w hw using fun j => canMap_surjective_of_surjective π hπ (1 ⊗ₜ[R] u j)
  choose S hS using fun j => TensorProduct.exists_finset (w j)
  refine ⟨Σ j, S j, inferInstance, fun k => k.2.1.1, fun k => k.2.1.2, fun k => Λ k.1,
    fun k => G_coaction_mem_hopfKer π _ (hΛ k.1), fun a => ?_⟩
  have h (j) : ∑ p : S j, p.1.1 * G (Λ j) (coaction π (p.1.2 * a))
      = ∑ i ∈ (ℛ R a).index, Λ j (u j * π ((ℛ R a).right i)) • (ℛ R a).left i := by
    simp_rw [← G_includeLeft_mul, map_mul, ← mul_assoc, ← canMap_tmul]
    rw [← map_sum, ← Finset.sum_mul, ← map_sum,
      Finset.sum_coe_sort (S j) fun p => p.1 ⊗ₜ[R] p.2, ← hS, hw,
      HopfKerHopf.coaction_repr π (ℛ R a), Finset.mul_sum, map_sum]
    simp
  simp_rw [Fintype.sum_sigma, h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hu, CoalgHomClass.counit_comp_apply]
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congr(TensorProduct.rid R A $(sum_tmul_counit_eq (R := R) (ℛ R a)))

end HopfAlgebra.HopfGaloisAux

namespace HopfAlgebra

open HopfGaloisAux

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [HopfAlgebra R A]
  {B : Type w} [CommRing B] [HopfAlgebra R B] [Module.Finite R B] [Module.Free R B]

/-- **Surjections onto finite free Hopf algebras are Hopf–Galois.** Let `R` be a commutative
ring, and `A`, `B` commutative Hopf algebras over `R` with `B` finite and free as an `R`-module.
Every surjective bialgebra map `π : A →ₐc[R] B` is Hopf–Galois (`HopfAlgebra.IsHopfGalois`): its
canonical map is surjective and its kernel is spanned by the balancing relations over the Hopf
kernel of `π`. -/
theorem isHopfGalois_of_surjective (π : A →ₐc[R] B) (hπ : Function.Surjective π) :
    IsHopfGalois π := by
  obtain ⟨ι, _, x, y, φ, hφ, hb⟩ := exists_dualBasis π hπ
  let Θ : A ⊗[R] B →ₗ[R] A ⊗[R] A := ∑ i, (TensorProduct.mk R A A).flip (x i) ∘ₗ
    (G (φ i)).restrictScalars R ∘ₗ LinearMap.mulLeft R (coaction π (y i))
  have hΘ (z : A ⊗[R] A) : Θ (canMap π z) - z ∈ Submodule.span R (balancingRelations π) := by
    induction z with
    | add z w hz hw => simpa only [map_add, add_sub_add_comm] using add_mem hz hw
    | tmul a b =>
      nth_rw 2 [← hb b]
      simp only [Θ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.restrictScalars_apply, LinearMap.flip_apply, TensorProduct.mk_apply, canMap_tmul,
        mul_left_comm (coaction π _), ← map_mul, G_includeLeft_mul, TensorProduct.tmul_sum,
        ← Finset.sum_sub_distrib]
      exact sum_mem fun i _ => Submodule.subset_span ⟨a, _, x i, hφ i _, by rw [mul_comm (x i)]⟩
  refine ⟨canMap_surjective_of_surjective π hπ, fun z hz => ?_⟩
  simpa [hz] using hΘ z

/-- **Finite projectivity over the Hopf kernel.** Let `R` be a commutative ring, and `A`, `B`
commutative Hopf algebras over `R` with `B` finite and free as an `R`-module. For a surjective
bialgebra map `π : A →ₐc[R] B`, `A` is a finite projective module over the Hopf kernel
`HopfAlgebra.hopfKer π`. -/
theorem finite_projective_hopfKer_of_surjective (π : A →ₐc[R] B)
    (hπ : Function.Surjective π) :
    Module.Finite ↥(hopfKer π) A ∧ Module.Projective ↥(hopfKer π) A := by
  obtain ⟨ι, _, x, y, φ, hφ, hb⟩ := exists_dualBasis π hπ
  let c : A →ₗ[hopfKer π] ι → hopfKer π := LinearMap.pi fun i =>
    { toFun a := ⟨G (φ i) (coaction π (y i * a)), hφ i _⟩
      map_add' a b := by ext; simp [mul_add]
      map_smul' s a := by
        ext
        simp [Subalgebra.smul_def, mul_left_comm (y i), coaction_eq_of_mem π s.2,
          G_includeLeft_mul] }
  have hc : Fintype.linearCombination (hopfKer π) x ∘ₗ c = LinearMap.id := by
    ext a
    simpa [Fintype.linearCombination_apply, c, Subalgebra.smul_def, mul_comm] using hb a
  exact ⟨.of_surjective (Fintype.linearCombination _ x) fun a => ⟨_, LinearMap.congr_fun hc a⟩,
    .of_split c _ hc⟩

end HopfAlgebra
