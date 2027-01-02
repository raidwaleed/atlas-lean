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

public import MathlibExt.Algebra.Homology.CochainChainGradedPairingHomology
public import MathlibExt.Algebra.Homology.CochainGradedPairingHomologyLaws
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Tactic.CategoryTheory.Slice

/-!
# Associativity of cochain–chain pairings on homology

Compatible termwise associativity identities descend to homology with the
original input and output comparisons. The ordered formula uses the ordinary
module braiding and associator. The proof reads the mixed pairings on cycle
representatives using the defining homology projection identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace HomologicalComplex.CochainChainGradedPairing

variable (R : Type u) [CommRing R]

/-- Let R be commutative in universe u, with all coefficient modules and complex terms in u. Let
P₁₂:K₁,K₂→K₁₂ be a cochain graded pairing and P_l:K₁₂,L→M_l, P₂₃:K₂,L→M₂₃, P_r:K₁,M₂₃→M_r mixed
pairings. For p,q,r∈ℕ put n=(p+q)+r and n′=q+(p+r). Given u_Z:Z_nL→Z_{n′}L, u_H:H_nL→H_{n′}L
with π_n≫u_H=u_Z≫π_{n′}, and c:H_rM_l→H_rM_r, suppose
c([P_l^Z(P₁₂^Z(x,y),z)])=[P_r^Z(x,P₂₃^Z(y,u_Zz))] for all cycles x,y,z in degrees p,q,n. Then
c((a∪_{12}b)⌢_l t)=a⌢_r(b⌢₂₃u_H(t)) for homology classes a,b,t. The tensor-map equation includes
the ordinary module associator. -/
theorem pairHomology_associativity
    {K₁ K₂ K₁₂ : CochainComplex (ModuleCat.{u} R) ℕ}
    {L M₂₃ Mₗ Mᵣ : ChainComplex (ModuleCat.{u} R) ℕ}
    (P₁₂ : CochainGradedPairing K₁ K₂ K₁₂)
    (Pₗ : CochainChainGradedPairing K₁₂ L Mₗ)
    (P₂₃ : CochainChainGradedPairing K₂ L M₂₃)
    (Pᵣ : CochainChainGradedPairing K₁ M₂₃ Mᵣ)
    (p q r : ℕ)
    (inputCycles : L.cycles ((p + q) + r) ⟶ L.cycles (q + (p + r)))
    (input : L.homology ((p + q) + r) ⟶ L.homology (q + (p + r)))
    (comparison : Mₗ.homology r ⟶ Mᵣ.homology r)
    (input_π : L.homologyπ ((p + q) + r) ≫ input =
      inputCycles ≫ L.homologyπ (q + (p + r)))
    (hcycles :
      (P₁₂.pairCycles p q ⊗ₘ 𝟙 (L.cycles ((p + q) + r))) ≫
          Pₗ.pairCycles (p + q) r ≫ Mₗ.homologyπ r ≫ comparison =
        (α_ (K₁.cycles p) (K₂.cycles q)
          (L.cycles ((p + q) + r))).hom ≫
          (𝟙 (K₁.cycles p) ⊗ₘ
            ((𝟙 (K₂.cycles q) ⊗ₘ inputCycles) ≫
              P₂₃.pairCycles q (p + r))) ≫
          Pᵣ.pairCycles p r ≫ Mᵣ.homologyπ r) :
    (P₁₂.pairHomology p q ⊗ₘ 𝟙 (L.homology ((p + q) + r))) ≫
        Pₗ.pairHomology (p + q) r ≫ comparison =
      (α_ (K₁.homology p) (K₂.homology q)
        (L.homology ((p + q) + r))).hom ≫
        (𝟙 (K₁.homology p) ⊗ₘ
          ((𝟙 (K₂.homology q) ⊗ₘ input) ≫
            P₂₃.pairHomology q (p + r))) ≫
        Pᵣ.pairHomology p r := by
  have mixedProjection
      {K : CochainComplex (ModuleCat.{u} R) ℕ}
      {A B : ChainComplex (ModuleCat.{u} R) ℕ}
      (P : CochainChainGradedPairing K A B) (i j : ℕ)
      (x : K.cycles i) (y : A.cycles (i + j)) :
      (P.pairHomology i j).hom
          ((K.homologyπ i).hom x ⊗ₜ[R] (A.homologyπ (i + j)).hom y) =
        (B.homologyπ j).hom ((P.pairCycles i j).hom (x ⊗ₜ[R] y)) :=
    ConcreteCategory.congr_hom (tensor_homologyπ_comp_pairHomology P i j) (x ⊗ₜ[R] y)
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  obtain ⟨x₀, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (K₁.homologyπ p)).mp inferInstance x
  obtain ⟨y₀, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (K₂.homologyπ q)).mp inferInstance y
  obtain ⟨z₀, rfl⟩ :=
    (ModuleCat.epi_iff_surjective
      (L.homologyπ ((p + q) + r))).mp inferInstance z
  change comparison.hom
      ((Pₗ.pairHomology (p + q) r).hom
        ((P₁₂.pairHomology p q).hom
            ((K₁.homologyπ p).hom x₀ ⊗ₜ[R]
              (K₂.homologyπ q).hom y₀) ⊗ₜ[R]
          (L.homologyπ ((p + q) + r)).hom z₀)) =
    (Pᵣ.pairHomology p r).hom
      ((K₁.homologyπ p).hom x₀ ⊗ₜ[R]
        (P₂₃.pairHomology q (p + r)).hom
          ((K₂.homologyπ q).hom y₀ ⊗ₜ[R]
            input.hom ((L.homologyπ ((p + q) + r)).hom z₀)))
  rw [HomologicalComplex.CochainGradedPairing.pairHomology_π_apply R P₁₂,
    mixedProjection Pₗ]
  have hinput := ConcreteCategory.congr_hom input_π z₀
  change input.hom ((L.homologyπ ((p + q) + r)).hom z₀) =
    (L.homologyπ (q + (p + r))).hom (inputCycles.hom z₀) at hinput
  rw [hinput, mixedProjection P₂₃, mixedProjection Pᵣ]
  exact ConcreteCategory.congr_hom hcycles
    ((x₀ ⊗ₜ[R] y₀) ⊗ₜ[R] z₀)

/-- Let R be commutative in universe u. Let K₁,K₂,K₁₂ be nonnegative cochain complexes and
L,M₂₃,M_l,M_r nonnegative chain complexes of R-modules with carriers in u. Let P₁₂ pair K₁,K₂
into K₁₂, and let P_l:K₁₂,L→M_l, P₂₃:K₂,L→M₂₃ and P_r:K₁,M₂₃→M_r be mixed graded pairings. For
p,q,r∈ℕ put n=(p+q)+r and n′=q+(p+r).

Choose degreewise maps u_X:L_n→L_{n′}, u_Z:Z_nL→Z_{n′}L, u_H:H_nL→H_{n′}L and
c_X:(M_l)_r→(M_r)_r, c_Z:Z_rM_l→Z_rM_r, c_H:H_rM_l→H_rM_r. Assume u_Z≫i_{L,n′}=i_{L,n}≫u_X,
π_{L,n}≫u_H=u_Z≫π_{L,n′}, c_Z≫i_{M_r,r}=i_{M_l,r}≫c_X and π_{M_l,r}≫c_H=c_Z≫π_{M_r,r}.

If c_X(P_l(P₁₂(x,y),z))=P_r(x,P₂₃(y,u_Xz)) on terms of degrees p,q,n, then c_H((a∪_{12}b)⌢_l
t)=a⌢_r(b⌢₂₃u_H(t)) on cohomology and homology classes. The tensor-map equality uses the
canonical module associator. -/
theorem pairHomology_associativity_of_pair
    {K₁ K₂ K₁₂ : CochainComplex (ModuleCat.{u} R) ℕ}
    {L M₂₃ Mₗ Mᵣ : ChainComplex (ModuleCat.{u} R) ℕ}
    (P₁₂ : CochainGradedPairing K₁ K₂ K₁₂)
    (Pₗ : CochainChainGradedPairing K₁₂ L Mₗ)
    (P₂₃ : CochainChainGradedPairing K₂ L M₂₃)
    (Pᵣ : CochainChainGradedPairing K₁ M₂₃ Mᵣ)
    (p q r : ℕ)
    (inputX : L.X ((p + q) + r) ⟶ L.X (q + (p + r)))
    (inputCycles : L.cycles ((p + q) + r) ⟶ L.cycles (q + (p + r)))
    (inputHomology : L.homology ((p + q) + r) ⟶
      L.homology (q + (p + r)))
    (outputX : Mₗ.X r ⟶ Mᵣ.X r)
    (outputCycles : Mₗ.cycles r ⟶ Mᵣ.cycles r)
    (outputHomology : Mₗ.homology r ⟶ Mᵣ.homology r)
    (inputCycles_i : inputCycles ≫ L.iCycles (q + (p + r)) =
      L.iCycles ((p + q) + r) ≫ inputX)
    (input_π : L.homologyπ ((p + q) + r) ≫ inputHomology =
      inputCycles ≫ L.homologyπ (q + (p + r)))
    (outputCycles_i : outputCycles ≫ Mᵣ.iCycles r =
      Mₗ.iCycles r ≫ outputX)
    (output_π : Mₗ.homologyπ r ≫ outputHomology =
      outputCycles ≫ Mᵣ.homologyπ r)
    (hpair :
      (P₁₂.pair p q ⊗ₘ 𝟙 (L.X ((p + q) + r))) ≫
          Pₗ.pair (p + q) r ≫ outputX =
        (α_ (K₁.X p) (K₂.X q) (L.X ((p + q) + r))).hom ≫
          (𝟙 (K₁.X p) ⊗ₘ
            ((𝟙 (K₂.X q) ⊗ₘ inputX) ≫
              P₂₃.pair q (p + r))) ≫
          Pᵣ.pair p r) :
    (P₁₂.pairHomology p q ⊗ₘ 𝟙 (L.homology ((p + q) + r))) ≫
        Pₗ.pairHomology (p + q) r ≫ outputHomology =
      (α_ (K₁.homology p) (K₂.homology q)
        (L.homology ((p + q) + r))).hom ≫
        (𝟙 (K₁.homology p) ⊗ₘ
          ((𝟙 (K₂.homology q) ⊗ₘ inputHomology) ≫
            P₂₃.pairHomology q (p + r))) ≫
        Pᵣ.pairHomology p r := by
  apply pairHomology_associativity R P₁₂ Pₗ P₂₃ Pᵣ p q r
    inputCycles inputHomology outputHomology input_π
  rw [output_π]
  simp only [← Category.assoc]
  congr 1
  apply (cancel_mono (Mᵣ.iCycles r)).1
  have hrightInner :
      ((𝟙 (K₂.cycles q) ⊗ₘ inputCycles) ≫
          P₂₃.pairCycles q (p + r)) ≫ M₂₃.iCycles (p + r) =
        (K₂.iCycles q ⊗ₘ L.iCycles ((p + q) + r)) ≫
          (𝟙 (K₂.X q) ⊗ₘ inputX) ≫ P₂₃.pair q (p + r) := by
    rw [Category.assoc, P₂₃.pairCycles_i]
    rw [← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.id_comp]
    rw [inputCycles_i]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp
  simp only [Category.assoc]
  rw [outputCycles_i, Pₗ.pairCycles_i_assoc, Pᵣ.pairCycles_i]
  slice_lhs 1 2 =>
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
  slice_rhs 2 3 =>
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
  rw [P₁₂.pairCycles_i]
  simp only [Category.id_comp]
  rw [hrightInner]
  have hleftTensor :
      (((K₁.iCycles p ⊗ₘ K₂.iCycles q) ≫ P₁₂.pair p q) ⊗ₘ
          L.iCycles ((p + q) + r)) =
        ((K₁.iCycles p ⊗ₘ K₂.iCycles q) ⊗ₘ
            L.iCycles ((p + q) + r)) ≫
          (P₁₂.pair p q ⊗ₘ 𝟙 (L.X ((p + q) + r))) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have hrightTensor :
      (K₁.iCycles p ⊗ₘ
          ((K₂.iCycles q ⊗ₘ L.iCycles ((p + q) + r)) ≫
            (𝟙 (K₂.X q) ⊗ₘ inputX) ≫ P₂₃.pair q (p + r))) =
        (K₁.iCycles p ⊗ₘ
            (K₂.iCycles q ⊗ₘ L.iCycles ((p + q) + r))) ≫
          (𝟙 (K₁.X p) ⊗ₘ
            ((𝟙 (K₂.X q) ⊗ₘ inputX) ≫
              P₂₃.pair q (p + r))) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  rw [hleftTensor, hrightTensor]
  simp only [Category.assoc]
  rw [← MonoidalCategory.associator_naturality_assoc]
  rw [hpair]

end HomologicalComplex.CochainChainGradedPairing

namespace HomologicalComplex.CochainChainGradedPairing

variable (R : Type u) [CommRing R]

/-- Let R be commutative in universe u, with all coefficient modules and complex terms in u. Let
P₁₂:K₁,K₂→K₁₂ be a cochain graded product and P_l:K₁₂,L→M_l, P₁:K₁,L→M₁, P₂:K₂,M₁→M_r mixed
pairings. For p,q,r put n=(p+q)+r, n′=p+(q+r), and choose u_Z:Z_nL→Z_{n′}L, u_H:H_nL→H_{n′}L
with π_n≫u_H=u_Z≫π_{n′}, and c:H_rM_l→H_rM_r. If c([P_l^Z(P₁₂^Z(x,y),z)])=[P₂^Z(y,P₁^Z(x,u_Zz))]
on cycles, then c((a∪b)⌢_l t)=b⌢₂(a⌢₁u_H(t)) on homology. The tensor-map expression uses
ordinary braiding of the cochain factors and the associator. -/
private theorem pairHomology_associativity_ordered
    {K₁ K₂ K₁₂ : CochainComplex (ModuleCat.{u} R) ℕ}
    {L M₁ Mₗ Mᵣ : ChainComplex (ModuleCat.{u} R) ℕ}
    (P₁₂ : CochainGradedPairing K₁ K₂ K₁₂)
    (Pₗ : CochainChainGradedPairing K₁₂ L Mₗ)
    (P₁ : CochainChainGradedPairing K₁ L M₁)
    (P₂ : CochainChainGradedPairing K₂ M₁ Mᵣ)
    (p q r : ℕ)
    (inputCycles : L.cycles ((p + q) + r) ⟶ L.cycles (p + (q + r)))
    (input : L.homology ((p + q) + r) ⟶ L.homology (p + (q + r)))
    (comparison : Mₗ.homology r ⟶ Mᵣ.homology r)
    (input_π : L.homologyπ ((p + q) + r) ≫ input =
      inputCycles ≫ L.homologyπ (p + (q + r)))
    (hcycles :
      (P₁₂.pairCycles p q ⊗ₘ 𝟙 (L.cycles ((p + q) + r))) ≫
          Pₗ.pairCycles (p + q) r ≫ Mₗ.homologyπ r ≫ comparison =
        ((β_ (K₁.cycles p) (K₂.cycles q)).hom ⊗ₘ
            𝟙 (L.cycles ((p + q) + r))) ≫
          (α_ (K₂.cycles q) (K₁.cycles p)
            (L.cycles ((p + q) + r))).hom ≫
          (𝟙 (K₂.cycles q) ⊗ₘ
            ((𝟙 (K₁.cycles p) ⊗ₘ inputCycles) ≫
              P₁.pairCycles p (q + r))) ≫
          P₂.pairCycles q r ≫ Mᵣ.homologyπ r) :
    (P₁₂.pairHomology p q ⊗ₘ 𝟙 (L.homology ((p + q) + r))) ≫
        Pₗ.pairHomology (p + q) r ≫ comparison =
      ((β_ (K₁.homology p) (K₂.homology q)).hom ⊗ₘ
          𝟙 (L.homology ((p + q) + r))) ≫
        (α_ (K₂.homology q) (K₁.homology p)
          (L.homology ((p + q) + r))).hom ≫
        (𝟙 (K₂.homology q) ⊗ₘ
          ((𝟙 (K₁.homology p) ⊗ₘ input) ≫
            P₁.pairHomology p (q + r))) ≫
        P₂.pairHomology q r := by
  have mixedProjection
      {K : CochainComplex (ModuleCat.{u} R) ℕ}
      {A B : ChainComplex (ModuleCat.{u} R) ℕ}
      (P : CochainChainGradedPairing K A B) (i j : ℕ)
      (x : K.cycles i) (y : A.cycles (i + j)) :
      (P.pairHomology i j).hom
          ((K.homologyπ i).hom x ⊗ₜ[R] (A.homologyπ (i + j)).hom y) =
        (B.homologyπ j).hom ((P.pairCycles i j).hom (x ⊗ₜ[R] y)) :=
    ConcreteCategory.congr_hom (tensor_homologyπ_comp_pairHomology P i j) (x ⊗ₜ[R] y)
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  obtain ⟨x₀, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (K₁.homologyπ p)).mp inferInstance x
  obtain ⟨y₀, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (K₂.homologyπ q)).mp inferInstance y
  obtain ⟨z₀, rfl⟩ :=
    (ModuleCat.epi_iff_surjective
      (L.homologyπ ((p + q) + r))).mp inferInstance z
  change comparison.hom
      ((Pₗ.pairHomology (p + q) r).hom
        ((P₁₂.pairHomology p q).hom
            ((K₁.homologyπ p).hom x₀ ⊗ₜ[R]
              (K₂.homologyπ q).hom y₀) ⊗ₜ[R]
          (L.homologyπ ((p + q) + r)).hom z₀)) =
    (P₂.pairHomology q r).hom
      ((K₂.homologyπ q).hom y₀ ⊗ₜ[R]
        (P₁.pairHomology p (q + r)).hom
          ((K₁.homologyπ p).hom x₀ ⊗ₜ[R]
            input.hom ((L.homologyπ ((p + q) + r)).hom z₀)))
  rw [HomologicalComplex.CochainGradedPairing.pairHomology_π_apply R P₁₂,
    mixedProjection Pₗ]
  have hinput := ConcreteCategory.congr_hom input_π z₀
  change input.hom ((L.homologyπ ((p + q) + r)).hom z₀) =
    (L.homologyπ (p + (q + r))).hom (inputCycles.hom z₀) at hinput
  rw [hinput, mixedProjection P₁, mixedProjection P₂]
  exact ConcreteCategory.congr_hom hcycles
    ((x₀ ⊗ₜ[R] y₀) ⊗ₜ[R] z₀)

/-- Let R be commutative in universe u. Let K₁,K₂,K₁₂ be nonnegative cochain complexes and
L,M₁,M_l,M_r nonnegative chain complexes of R-modules with carriers in u. Let P₁₂ pair K₁,K₂
into K₁₂, and let P_l:K₁₂,L→M_l, P₁:K₁,L→M₁ and P₂:K₂,M₁→M_r be mixed graded pairings. For
p,q,r∈ℕ put n=(p+q)+r and n′=p+(q+r).

Choose maps u_X:L_n→L_{n′}, u_Z:Z_nL→Z_{n′}L, u_H:H_nL→H_{n′}L and c_X:(M_l)_r→(M_r)_r,
c_Z:Z_rM_l→Z_rM_r, c_H:H_rM_l→H_rM_r. Assume u_Z≫i_{L,n′}=i_{L,n}≫u_X, π_{L,n}≫u_H=u_Z≫π_{L,n′},
c_Z≫i_{M_r,r}=i_{M_l,r}≫c_X and π_{M_l,r}≫c_H=c_Z≫π_{M_r,r}.

If c_X(P_l(P₁₂(x,y),z))=P₂(y,P₁(x,u_Xz)) on terms of degrees p,q,n, with the ordinary module
braiding exchanging x,y before reassociation, then c_H((a∪_{12}b)⌢_l t)=b⌢₂(a⌢₁u_H(t)) on
classes. The conclusion uses that same ordinary braiding and associator. -/
public theorem pairHomology_associativity_ordered_of_pair
    {K₁ K₂ K₁₂ : CochainComplex (ModuleCat.{u} R) ℕ}
    {L M₁ Mₗ Mᵣ : ChainComplex (ModuleCat.{u} R) ℕ}
    (P₁₂ : CochainGradedPairing K₁ K₂ K₁₂)
    (Pₗ : CochainChainGradedPairing K₁₂ L Mₗ)
    (P₁ : CochainChainGradedPairing K₁ L M₁)
    (P₂ : CochainChainGradedPairing K₂ M₁ Mᵣ)
    (p q r : ℕ)
    (inputX : L.X ((p + q) + r) ⟶ L.X (p + (q + r)))
    (inputCycles : L.cycles ((p + q) + r) ⟶ L.cycles (p + (q + r)))
    (inputHomology : L.homology ((p + q) + r) ⟶
      L.homology (p + (q + r)))
    (outputX : Mₗ.X r ⟶ Mᵣ.X r)
    (outputCycles : Mₗ.cycles r ⟶ Mᵣ.cycles r)
    (outputHomology : Mₗ.homology r ⟶ Mᵣ.homology r)
    (inputCycles_i : inputCycles ≫ L.iCycles (p + (q + r)) =
      L.iCycles ((p + q) + r) ≫ inputX)
    (input_π : L.homologyπ ((p + q) + r) ≫ inputHomology =
      inputCycles ≫ L.homologyπ (p + (q + r)))
    (outputCycles_i : outputCycles ≫ Mᵣ.iCycles r =
      Mₗ.iCycles r ≫ outputX)
    (output_π : Mₗ.homologyπ r ≫ outputHomology =
      outputCycles ≫ Mᵣ.homologyπ r)
    (hpair :
      (P₁₂.pair p q ⊗ₘ 𝟙 (L.X ((p + q) + r))) ≫
          Pₗ.pair (p + q) r ≫ outputX =
        ((β_ (K₁.X p) (K₂.X q)).hom ⊗ₘ
            𝟙 (L.X ((p + q) + r))) ≫
          (α_ (K₂.X q) (K₁.X p) (L.X ((p + q) + r))).hom ≫
          (𝟙 (K₂.X q) ⊗ₘ
            ((𝟙 (K₁.X p) ⊗ₘ inputX) ≫
              P₁.pair p (q + r))) ≫
          P₂.pair q r) :
    (P₁₂.pairHomology p q ⊗ₘ 𝟙 (L.homology ((p + q) + r))) ≫
        Pₗ.pairHomology (p + q) r ≫ outputHomology =
      ((β_ (K₁.homology p) (K₂.homology q)).hom ⊗ₘ
          𝟙 (L.homology ((p + q) + r))) ≫
        (α_ (K₂.homology q) (K₁.homology p)
          (L.homology ((p + q) + r))).hom ≫
        (𝟙 (K₂.homology q) ⊗ₘ
          ((𝟙 (K₁.homology p) ⊗ₘ inputHomology) ≫
            P₁.pairHomology p (q + r))) ≫
        P₂.pairHomology q r := by
  apply pairHomology_associativity_ordered R P₁₂ Pₗ P₁ P₂ p q r
    inputCycles inputHomology outputHomology input_π
  rw [output_π]
  simp only [← Category.assoc]
  congr 1
  apply (cancel_mono (Mᵣ.iCycles r)).1
  have hinner :
      ((𝟙 (K₁.cycles p) ⊗ₘ inputCycles) ≫
          P₁.pairCycles p (q + r)) ≫ M₁.iCycles (q + r) =
        (K₁.iCycles p ⊗ₘ L.iCycles ((p + q) + r)) ≫
          (𝟙 (K₁.X p) ⊗ₘ inputX) ≫ P₁.pair p (q + r) := by
    rw [Category.assoc, P₁.pairCycles_i]
    rw [← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.id_comp]
    rw [inputCycles_i]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp
  simp only [Category.assoc]
  rw [outputCycles_i, Pₗ.pairCycles_i_assoc, P₂.pairCycles_i]
  slice_lhs 1 2 =>
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
  slice_rhs 3 4 =>
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
  rw [P₁₂.pairCycles_i]
  simp only [Category.id_comp]
  rw [hinner]
  have hleftTensor :
      (((K₁.iCycles p ⊗ₘ K₂.iCycles q) ≫ P₁₂.pair p q) ⊗ₘ
          L.iCycles ((p + q) + r)) =
        ((K₁.iCycles p ⊗ₘ K₂.iCycles q) ⊗ₘ
            L.iCycles ((p + q) + r)) ≫
          (P₁₂.pair p q ⊗ₘ 𝟙 (L.X ((p + q) + r))) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have hrightTensor :
      (K₂.iCycles q ⊗ₘ
          ((K₁.iCycles p ⊗ₘ L.iCycles ((p + q) + r)) ≫
            (𝟙 (K₁.X p) ⊗ₘ inputX) ≫ P₁.pair p (q + r))) =
        (K₂.iCycles q ⊗ₘ
            (K₁.iCycles p ⊗ₘ L.iCycles ((p + q) + r))) ≫
          (𝟙 (K₂.X q) ⊗ₘ
            ((𝟙 (K₁.X p) ⊗ₘ inputX) ≫
              P₁.pair p (q + r))) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  rw [hleftTensor, hrightTensor]
  simp only [Category.assoc]
  rw [← MonoidalCategory.associator_naturality_assoc]
  slice_rhs 1 2 =>
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.id_comp]
  rw [← BraidedCategory.braiding_naturality]
  rw [← Category.comp_id (L.iCycles ((p + q) + r))]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  rw [hpair]
  simp

end HomologicalComplex.CochainChainGradedPairing

end
