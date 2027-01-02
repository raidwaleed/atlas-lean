/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.LinearAlgebra.TensorPower.Quotient
public import MathlibExt.Algebra.Homology.Hochschild.NormalizedLevels
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedQuotient
public import MathlibExt.Algebra.Homology.HomologicalComplex.ChangeObjects
public import MathlibExt.Algebra.Homology.Hochschild.Simplicial
public import MathlibExt.Algebra.Homology.Hochschild.Maps
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Normalized coefficient Hochschild chains

Let k be a commutative ring and A a k-module with a distinguished
element 1. The module Ā=A/span_k{1} gives normalized tensor terms
M ⊗[k] Ā^{⊗n} for every k-module M. The factorwise quotient is
surjective, and its kernel is the k-span of tensors with a tail factor
in span_k{1}. These constructions require only module structures.

For an associative unital k-algebra A and a compatible A-bimodule M,
the quotient by simplicial unit degeneracies has exactly these tensor
coordinates. The full Hochschild boundary descends by first evaluating
its products in A and then taking their ground-module classes.
The normalization projection is a quasi-isomorphism and every chain
map killing unit degeneracies factors through it.

The comparison of coefficient-only lifts with whole-tensor lifts
commutes with normalization. A unital algebra map and a coefficient map
preserving both bimodule actions induce normalized chain maps at any
common carrier height. All scalar, algebra, coefficient and lift worlds
are independent.

Reference: J.-L. Loday, Cyclic Homology, §1.1, for normalization of
Hochschild chains.
-/

@[expose] public section
noncomputable section

open CategoryTheory Category Limits Opposite AlgebraicTopology
open scoped TensorProduct Simplicial BigOperators

universe u v w z t s

namespace ModuleCat.Algebra.Hochschild

attribute [local instance] uliftSMulCommClass

section CoefficientBar

variable (k : Type u) (A : Type v) (M : Type w)
  [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M]
  [Module A M] [Module Aᵐᵒᵖ M] [Module k M]
  [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M]
  [SMulCommClass k Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The degeneracy quotient 𝒩 is the chain complex obtained from
the coefficient simplicial bar by quotienting its degenerate chains. -/
def nativeNormalizedComplex : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  NormalizedQuotient.obj (coefficientBar k A M)

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The raw Hochschild chain complex maps to its degeneracy quotient
𝒩 by the projection of the coefficient simplicial bar, transported
through the tensor coordinates of each bar term. -/
def nativeNormalizationProjection : chainComplex k A M ⟶ nativeNormalizedComplex k A M :=
  (chainComplexIso k A M).hom ≫ NormalizedQuotient.projection (coefficientBar k A M)

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let κ_n:B_n(A,M)≃C_n be the coefficient bar coordinates.
The component of the raw projection to 𝒩 is the bar degeneracy
quotient after κ_n⁻¹. -/
@[simp]
theorem nativeNormalizationProjection_f (n : ℕ) :
    (nativeNormalizationProjection k A M).f n =
      (coefficientBarObjIso k A M n).inv ≫
        (NormalizedQuotient.projection (coefficientBar k A M)).f n := by
  rfl

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Each degree component C_n→𝒩_n of the raw normalization
projection is an epimorphism of k-modules. -/
instance nativeNormalizationProjection_f_epi (n : ℕ) :
    Epi ((nativeNormalizationProjection k A M).f n) := by
  exact (epi_comp_iff_of_epi (coefficientBarObjIso k A M n).inv
    ((NormalizedQuotient.projection (coefficientBar k A M)).f n)).2
      (NormalizedQuotient.projection_f_epi (coefficientBar k A M) n)

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
For the coordinate maps κ_n:B_n(A,M)≃C_n, the simplicial
degeneracy and unit-insertion map satisfy
κ_{n+1} σ_i^{bar} = σ_i^{tensor} κ_n. -/
@[reassoc]
theorem coefficientBarObjIso_hom_degeneracy (n : ℕ) (i : Fin (n + 1)) :
    (coefficientBarObjIso k A M n).hom ≫ degeneracy k A M n i =
      (coefficientBar k A M).σ i ≫ (coefficientBarObjIso k A M (n + 1)).hom := by
  rw [degeneracy]
  simp only [Iso.hom_inv_id_assoc]

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The raw projection p:C_*→𝒩 annihilates every unit-insertion
degeneracy: p_{n+1} σ_i = 0 for 0≤i≤n. -/
@[reassoc]
theorem degeneracy_nativeNormalizationProjection (n : ℕ) (i : Fin (n + 1)) :
    degeneracy k A M n i ≫ (nativeNormalizationProjection k A M).f (n + 1) = 0 := by
  change
    ((coefficientBarObjIso k A M n).inv ≫ (coefficientBar k A M).σ i ≫
      (coefficientBarObjIso k A M (n + 1)).hom) ≫
      ((coefficientBarObjIso k A M (n + 1)).inv ≫
        (NormalizedQuotient.projection (coefficientBar k A M)).f (n + 1)) = 0
  simp only [Category.assoc, Iso.hom_inv_id_assoc,
    NormalizedQuotient.degeneracy_comp_projection, Limits.comp_zero]

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
If a:Fin(n+1)→A has a tail entry a_i=1, then the raw
projection to 𝒩_{n+1} sends m ⊗ tprod(a) to zero. -/
theorem nativeNormalizationProjection_unit_factor (n : ℕ) (m : M)
    (a : Fin (n + 1) → A) (i : Fin (n + 1)) (hi : a i = 1) :
    ((nativeNormalizationProjection k A M).f (n + 1)).hom
      (m ⊗ₜ[k] PiTensorProduct.tprod k a) = 0 := by
  let b : Fin n → A := Fin.removeNth i a
  have ha : hochschildInsertOne i b = a := by
    dsimp only [hochschildInsertOne, b]
    rw [Fin.insertNth_removeNth]
    funext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj]
  have hvalue := degeneracy_tprod k A M n i m b
  rw [ha] at hvalue
  have hzero : (degeneracy k A M n i ≫
      (nativeNormalizationProjection k A M).f (n + 1)).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k b) = 0 := by
    rw [degeneracy_nativeNormalizationProjection, ModuleCat.hom_zero, LinearMap.zero_apply]
  change ((nativeNormalizationProjection k A M).f (n + 1)).hom
    ((degeneracy k A M n i).hom (m ⊗ₜ[k] PiTensorProduct.tprod k b)) = 0 at hzero
  rw [hvalue] at hzero
  exact hzero

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
If one tail factor a_i belongs to span_k{1}, the raw projection
C_n→𝒩_n sends m ⊗ tprod(a) to zero. -/
theorem nativeNormalizationProjection_relation (n : ℕ) (m : M) (a : Fin n → A)
    (i : Fin n) (hi : a i ∈ unitSubmodule k A) :
    ((nativeNormalizationProjection k A M).f n).hom
      (m ⊗ₜ[k] PiTensorProduct.tprod k a) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      let p : (M ⊗[k] TensorPower k (n + 1) A) →ₗ[k]
          (nativeNormalizedComplex k A M).X (n + 1) :=
        ((nativeNormalizationProjection k A M).f (n + 1)).hom
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hi
      let b : Fin (n + 1) → A := Function.update a i 1
      have ha : Function.update a i (c • (1 : A)) = a := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [hc]
        · simp [hj]
      have ht : PiTensorProduct.tprod k a = c • PiTensorProduct.tprod k b := by
        calc
          _ = PiTensorProduct.tprod k (Function.update a i (c • (1 : A))) :=
            congrArg (PiTensorProduct.tprod k) ha.symm
          _ = _ := (PiTensorProduct.tprod k).map_update_smul a i c 1
      have hb : p (m ⊗ₜ[k] PiTensorProduct.tprod k b) = 0 :=
        nativeNormalizationProjection_unit_factor k A M n m b i (by simp [b])
      change p (m ⊗ₜ[k] PiTensorProduct.tprod k a) = 0
      calc
        _ = p (m ⊗ₜ[k] (c • PiTensorProduct.tprod k b)) :=
          congrArg p (congrArg (fun y => m ⊗ₜ[k] y) ht)
        _ = p (c • (m ⊗ₜ[k] PiTensorProduct.tprod k b)) :=
          congrArg p (TensorProduct.tmul_smul c m (PiTensorProduct.tprod k b))
        _ = c • p (m ⊗ₜ[k] PiTensorProduct.tprod k b) := p.map_smul c _
        _ = 0 := (congrArg (fun x => c • x) hb).trans (smul_zero c)

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The factorwise projection π_{n+1}:C_{n+1}→N_{n+1}
annihilates every tensor unit-degeneracy σ_i:C_n→C_{n+1}. -/
@[reassoc]
theorem degeneracy_normalizationLevelMap (n : ℕ) (i : Fin (n + 1)) :
    degeneracy k A M n i ≫ normalizationLevelMap k A M (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply tensorPower_ext
  intro m a
  change (normalizationLevelMap k A M (n + 1)).hom
    ((degeneracy k A M n i).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a)) = 0
  rw [degeneracy_tprod]
  exact normalizationLevelMap_unit_factor k A M (n + 1) m _ i (by
    simp [hochschildInsertOne])

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let π_n:C_n→N_n be the factorwise quotient map and let
𝒩 be the degeneracy quotient of the coefficient simplicial bar.
The raw tensor quotient factors uniquely through 𝒩_n,
giving e_n:𝒩_n→N_n with e_n p_n=π_n. -/
def projectionToNormalizedLevel (n : ℕ) :
    (nativeNormalizedComplex k A M).X n ⟶ normalizedChainLevel k A M n :=
  NormalizedQuotient.descAt (coefficientBar k A M) n
    ((coefficientBarObjIso k A M n).hom ≫ normalizationLevelMap k A M n) (by
      cases n with
      | zero =>
          exact (DoldKan.degeneraciesVanish_zero_iff_true
            (X := coefficientBar k A M) _).2 True.intro
      | succ n =>
          apply (DoldKan.degeneraciesVanish_succ_iff
            (X := coefficientBar k A M) _).2
          intro i
          calc
            _ = ((coefficientBar k A M).σ i ≫
                (coefficientBarObjIso k A M (n + 1)).hom) ≫
                  normalizationLevelMap k A M (n + 1) := (Category.assoc _ _ _).symm
            _ = ((coefficientBarObjIso k A M n).hom ≫ degeneracy k A M n i) ≫
                normalizationLevelMap k A M (n + 1) :=
              congrArg (fun f => f ≫ normalizationLevelMap k A M (n + 1))
                (coefficientBarObjIso_hom_degeneracy k A M n i).symm
            _ = 0 := by
              rw [Category.assoc, degeneracy_normalizationLevelMap, Limits.comp_zero])

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let π_n:C_n→N_n be the factorwise quotient map and let
𝒩 be the degeneracy quotient of the coefficient simplicial bar.
The coordinate descent satisfies e_n p_n=π_n, where
p_n:C_n→𝒩_n is the simplicial degeneracy projection. -/
@[reassoc]
theorem nativeNormalizationProjection_projectionToLevel (n : ℕ) :
    (nativeNormalizationProjection k A M).f n ≫ projectionToNormalizedLevel k A M n =
      normalizationLevelMap k A M n := by
  have hq :
      (NormalizedQuotient.projection (coefficientBar k A M)).f n ≫
        (projectionToNormalizedLevel k A M n :
          (NormalizedQuotient.obj (coefficientBar k A M)).X n ⟶
            normalizedChainLevel k A M n) =
      (coefficientBarObjIso k A M n).hom ≫ normalizationLevelMap k A M n := by
    unfold projectionToNormalizedLevel
    exact NormalizedQuotient.projection_f_descAt _ _ _ _
  change
    ((coefficientBarObjIso k A M n).inv ≫
      (NormalizedQuotient.projection (coefficientBar k A M)).f n) ≫
      (projectionToNormalizedLevel k A M n :
        (NormalizedQuotient.obj (coefficientBar k A M)).X n ⟶
          normalizedChainLevel k A M n) = normalizationLevelMap k A M n
  calc
    _ = (coefficientBarObjIso k A M n).inv ≫
        ((NormalizedQuotient.projection (coefficientBar k A M)).f n ≫
          projectionToNormalizedLevel k A M n) := Category.assoc _ _ _
    _ = (coefficientBarObjIso k A M n).inv ≫
        ((coefficientBarObjIso k A M n).hom ≫ normalizationLevelMap k A M n) :=
      congrArg (fun f : (coefficientBar k A M).obj (op ⦋n⦌) ⟶
        normalizedChainLevel k A M n => (coefficientBarObjIso k A M n).inv ≫ f) hq
    _ = normalizationLevelMap k A M n :=
      (coefficientBarObjIso k A M n).inv_hom_id_assoc _

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let π_n:C_n→N_n be the factorwise quotient map and let
𝒩 be the degeneracy quotient of the coefficient simplicial bar.
The quotient universal property gives r_n:N_n→𝒩_n
satisfying r_n π_n=p_n. It is inverse to the degree-coordinate map e_n. -/
def normalizedLevelSection (n : ℕ) :
    normalizedChainLevel k A M n ⟶ (nativeNormalizedComplex k A M).X n :=
  ModuleCat.ofHom (TensorPower.liftCoefficientQuotient (unitSubmodule k A) M n
    ((nativeNormalizationProjection k A M).f n).hom
    ((TensorPower.coefficientQuotientRelations_le_ker_iff _ _ _ _).2
      (nativeNormalizationProjection_relation k A M n)))

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let π_n:C_n→N_n be the factorwise quotient map and let
𝒩 be the degeneracy quotient of the coefficient simplicial bar.
The inverse coordinate map satisfies r_n π_n=p_n on the
whole raw degree-n tensor module. -/
@[reassoc]
theorem normalizationLevelMap_section (n : ℕ) :
    normalizationLevelMap k A M n ≫ normalizedLevelSection k A M n =
      (nativeNormalizationProjection k A M).f n := by
  apply ModuleCat.hom_ext
  exact TensorPower.liftCoefficientQuotient_comp _ _ _ _ _

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let π_n:C_n→N_n be the factorwise quotient map and let
𝒩 be the degeneracy quotient of the coefficient simplicial bar.
The two quotient factorizations give the canonical k-module
isomorphism e_n:𝒩_n≅N_n=M ⊗[k] Ā^{⊗n}. -/
def normalizationCoordinates (n : ℕ) :
    (nativeNormalizedComplex k A M).X n ≅ normalizedChainLevel k A M n where
  hom := projectionToNormalizedLevel k A M n
  inv := normalizedLevelSection k A M n
  hom_inv_id := by
    let p : chainLevel k A M n ⟶ (nativeNormalizedComplex k A M).X n :=
      (nativeNormalizationProjection k A M).f n
    letI : Epi p := nativeNormalizationProjection_f_epi k A M n
    have hq : p ≫ projectionToNormalizedLevel k A M n =
        normalizationLevelMap k A M n :=
      nativeNormalizationProjection_projectionToLevel k A M n
    have hs : normalizationLevelMap k A M n ≫ normalizedLevelSection k A M n = p :=
      normalizationLevelMap_section k A M n
    apply (cancel_epi p).1
    change p ≫ (projectionToNormalizedLevel k A M n ≫ normalizedLevelSection k A M n) =
      p ≫ 𝟙 ((nativeNormalizedComplex k A M).X n)
    calc
      _ = (p ≫ projectionToNormalizedLevel k A M n) ≫ normalizedLevelSection k A M n :=
        (Category.assoc _ _ _).symm
      _ = normalizationLevelMap k A M n ≫ normalizedLevelSection k A M n :=
        congrArg (fun f : chainLevel k A M n ⟶ normalizedChainLevel k A M n =>
          f ≫ normalizedLevelSection k A M n) hq
      _ = p := hs
      _ = _ := (Category.comp_id p).symm
  inv_hom_id := by
    let p : chainLevel k A M n ⟶ (nativeNormalizedComplex k A M).X n :=
      (nativeNormalizationProjection k A M).f n
    have hq : p ≫ projectionToNormalizedLevel k A M n =
        normalizationLevelMap k A M n :=
      nativeNormalizationProjection_projectionToLevel k A M n
    have hs : normalizationLevelMap k A M n ≫ normalizedLevelSection k A M n = p :=
      normalizationLevelMap_section k A M n
    apply (cancel_epi (normalizationLevelMap k A M n)).1
    calc
      normalizationLevelMap k A M n ≫
          (normalizedLevelSection k A M n ≫ projectionToNormalizedLevel k A M n) =
          (normalizationLevelMap k A M n ≫ normalizedLevelSection k A M n) ≫
            projectionToNormalizedLevel k A M n := (Category.assoc _ _ _).symm
      _ = p ≫ projectionToNormalizedLevel k A M n :=
        congrArg (fun f : chainLevel k A M n ⟶ (nativeNormalizedComplex k A M).X n =>
          f ≫ projectionToNormalizedLevel k A M n) hs
      _ = normalizationLevelMap k A M n := hq
      _ = _ := (Category.comp_id (normalizationLevelMap k A M n)).symm

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let π_n:C_n→N_n be the factorwise quotient map and let
𝒩 be the degeneracy quotient of the coefficient simplicial bar.
Transport the differential of 𝒩 along e_n:𝒩_n≅N_n.
This gives the normalized Hochschild complex with terms N_n and
differential e_n d^{𝒩}_{n+1} e_{n+1}⁻¹. -/
def normalizedChainComplex : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  (nativeNormalizedComplex k A M).changeObjects (normalizationCoordinates k A M)

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The degree-n object of the normalized Hochschild complex is
exactly N_n=M ⊗[k] Ā^{⊗n} in ModuleCat over k. -/
@[simp]
theorem normalizedChainComplex_X (n : ℕ) :
    (normalizedChainComplex k A M).X n = normalizedChainLevel k A M n := rfl

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let π_n:C_n→N_n be the factorwise quotient map and let
𝒩 be the degeneracy quotient of the coefficient simplicial bar.
The degree-coordinate isomorphisms e_n form a chain isomorphism
from the degeneracy-quotient complex 𝒩 to the normalized complex
with tensor terms N_n. -/
def normalizationIso : nativeNormalizedComplex k A M ≅ normalizedChainComplex k A M :=
  (nativeNormalizedComplex k A M).changeObjectsIso (normalizationCoordinates k A M)

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let π_n:C_n→N_n be the factorwise quotient map and let
𝒩 be the degeneracy quotient of the coefficient simplicial bar.
The degree-n component of the chain isomorphism 𝒩≅N_*
is the canonical degree-coordinate map e_n. -/
@[simp]
theorem normalizationIso_hom_f (n : ℕ) :
    (normalizationIso k A M).hom.f n = (normalizationCoordinates k A M n).hom := rfl

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The normalization chain projection π:C_*(A,M)→N_*(A,M)
fixes M and takes each algebra tail factor to its ground-module class. -/
def normalizationProjection : chainComplex k A M ⟶ normalizedChainComplex k A M :=
  nativeNormalizationProjection k A M ≫ (normalizationIso k A M).hom

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The degree-n component of the normalization chain projection is
π_n=id_M ⊗ q_A^{⊗n}. -/
@[simp]
theorem normalizationProjection_f (n : ℕ) :
    (normalizationProjection k A M).f n = normalizationLevelMap k A M n := by
  change (nativeNormalizationProjection k A M).f n ≫
      (projectionToNormalizedLevel k A M n :
        (nativeNormalizedComplex k A M).X n ⟶ normalizedChainLevel k A M n) =
    normalizationLevelMap k A M n
  exact nativeNormalizationProjection_projectionToLevel k A M n

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The normalization projection C_*(A,M)→N_*(A,M) is an
epimorphism in the category of k-module chain complexes. -/
instance normalizationProjection_epi : Epi (normalizationProjection k A M) := by
  letI : Epi (nativeNormalizationProjection k A M) :=
    HomologicalComplex.epi_of_epi_f _ (nativeNormalizationProjection_f_epi k A M)
  exact (inferInstance :
    Epi (nativeNormalizationProjection k A M ≫ (normalizationIso k A M).hom))

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The normalization projection is a quasi-isomorphism: it induces
an isomorphism on Hochschild homology in every degree. -/
instance normalizationProjection_quasiIso : QuasiIso (normalizationProjection k A M) := by
  let e : chainComplex k A M ≅
      (alternatingFaceMapComplex (ModuleCat.{max u v w} k)).obj (coefficientBar k A M) :=
    chainComplexIso k A M
  let p : (alternatingFaceMapComplex (ModuleCat.{max u v w} k)).obj
      (coefficientBar k A M) ⟶ NormalizedQuotient.obj (coefficientBar k A M) :=
    NormalizedQuotient.projection (coefficientBar k A M)
  letI : QuasiIso p := NormalizedQuotient.projection_quasiIso (coefficientBar k A M)
  letI : QuasiIso (nativeNormalizationProjection k A M) :=
    _root_.quasiIso_comp e.hom p
  exact _root_.quasiIso_comp
    (nativeNormalizationProjection k A M) (normalizationIso k A M).hom

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The full Hochschild boundary descends through the quotient:
b̄_{n+1} π_{n+1}=π_n b_{n+1}.
The normalized differential is taken on the whole alternating face sum. -/
@[reassoc]
theorem normalizationLevelMap_d (n : ℕ) :
    normalizationLevelMap k A M (n + 1) ≫ (normalizedChainComplex k A M).d (n + 1) n =
      boundary k A M n ≫ normalizationLevelMap k A M n := by
  let d : normalizedChainLevel k A M (n + 1) ⟶ normalizedChainLevel k A M n :=
    (normalizedChainComplex k A M).d (n + 1) n
  let b : chainLevel k A M (n + 1) ⟶ chainLevel k A M n :=
    (chainComplex k A M).d (n + 1) n
  let f₁ : chainLevel k A M (n + 1) ⟶ normalizedChainLevel k A M (n + 1) :=
    (normalizationProjection k A M).f (n + 1)
  let f₀ : chainLevel k A M n ⟶ normalizedChainLevel k A M n :=
    (normalizationProjection k A M).f n
  have h : f₁ ≫ d = b ≫ f₀ := (normalizationProjection k A M).comm (n + 1) n
  have hf₁ : f₁ = normalizationLevelMap k A M (n + 1) :=
    normalizationProjection_f k A M (n + 1)
  have hf₀ : f₀ = normalizationLevelMap k A M n := normalizationProjection_f k A M n
  have hb : b = boundary k A M n := chainComplex_d k A M n
  change normalizationLevelMap k A M (n + 1) ≫ d =
    boundary k A M n ≫ normalizationLevelMap k A M n
  calc
    _ = f₁ ≫ d :=
      congrArg (fun f : chainLevel k A M (n + 1) ⟶ normalizedChainLevel k A M (n + 1) =>
        f ≫ d) hf₁.symm
    _ = b ≫ f₀ := h
    _ = boundary k A M n ≫ normalizationLevelMap k A M n :=
      congrArg₂ (fun (f : chainLevel k A M (n + 1) ⟶ chainLevel k A M n)
        (g : chainLevel k A M n ⟶ normalizedChainLevel k A M n) => f ≫ g) hb hf₀

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
On representatives m ⊗ [a_1] ⊗ ⋯ ⊗ [a_{n+1}], the normalized
boundary is
(ma_1) ⊗ [a_2] ⊗ ⋯ ⊗ [a_{n+1}]
+ ∑_{i=1}^{n} (−1)^i m ⊗ ⋯ ⊗ [a_i a_{i+1}] ⊗ ⋯
+ (−1)^{n+1}(a_{n+1}m) ⊗ [a_1] ⊗ ⋯ ⊗ [a_n].
Each bracketed product is computed in A before the quotient. -/
theorem normalizedChainComplex_d_tmul_tprod (n : ℕ) (m : M) (a : Fin (n + 1) → A) :
    ((normalizedChainComplex k A M).d (n + 1) n).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k (fun i => (unitSubmodule k A).mkQ (a i))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (normalizationLevelMap k A M n).hom (faceValue k A M n i m a) := by
  let d : (M ⊗[k] TensorPower k (n + 1) (quotientCarrier k A)) →ₗ[k]
      M ⊗[k] TensorPower k n (quotientCarrier k A) :=
    ((normalizedChainComplex k A M).d (n + 1) n).hom
  let q₁ : (M ⊗[k] TensorPower k (n + 1) A) →ₗ[k]
      M ⊗[k] TensorPower k (n + 1) (quotientCarrier k A) :=
    (normalizationLevelMap k A M (n + 1)).hom
  let q₀ : (M ⊗[k] TensorPower k n A) →ₗ[k]
      M ⊗[k] TensorPower k n (quotientCarrier k A) :=
    (normalizationLevelMap k A M n).hom
  let b : (M ⊗[k] TensorPower k (n + 1) A) →ₗ[k] M ⊗[k] TensorPower k n A :=
    (boundary k A M n).hom
  have hd : d.comp q₁ = q₀.comp b :=
    congrArg (fun f : chainLevel k A M (n + 1) ⟶ normalizedChainLevel k A M n => f.hom)
      (normalizationLevelMap_d k A M n)
  have hq : q₁ (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      m ⊗ₜ[k] PiTensorProduct.tprod k (fun i => (unitSubmodule k A).mkQ (a i)) :=
    normalizationLevelMap_tmul_tprod k A M (n + 1) m a
  have hb : b (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • faceValue k A M n i m a :=
    boundary_tprod k A M n m a
  have h : d (q₁ (m ⊗ₜ[k] PiTensorProduct.tprod k a)) =
      q₀ (b (m ⊗ₜ[k] PiTensorProduct.tprod k a)) :=
    DFunLike.congr_fun hd (m ⊗ₜ[k] PiTensorProduct.tprod k a)
  change d (m ⊗ₜ[k] PiTensorProduct.tprod k (fun i => (unitSubmodule k A).mkQ (a i))) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • q₀ (faceValue k A M n i m a)
  calc
    _ = d (q₁ (m ⊗ₜ[k] PiTensorProduct.tprod k a)) := congrArg d hq.symm
    _ = q₀ (b (m ⊗ₜ[k] PiTensorProduct.tprod k a)) := h
    _ = q₀ (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • faceValue k A M n i m a) :=
      congrArg q₀ hb
    _ = _ := by simp only [map_sum, map_zsmul]

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
For a k-module T in the common universe and a linear map
f:C_n→T annihilating all degree-n unit degeneracies, there is
an induced map f̄:N_n→T through the normalized tensor quotient. -/
def normalizationDescAt (n : ℕ) {T : ModuleCat.{max u v w} k}
    (f : chainLevel k A M n ⟶ T)
    (h : DoldKan.DegeneraciesVanish ((coefficientBarObjIso k A M n).hom ≫ f)) :
    normalizedChainLevel k A M n ⟶ T :=
  (normalizationCoordinates k A M n).inv ≫
    NormalizedQuotient.descAt (coefficientBar k A M) n
      ((coefficientBarObjIso k A M n).hom ≫ f) h

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
If f:C_n→T kills the unit degeneracies, its induced map
f̄:N_n→T satisfies f̄ π_n=f. -/
@[reassoc]
theorem normalizationLevelMap_descAt (n : ℕ) {T : ModuleCat.{max u v w} k}
    (f : chainLevel k A M n ⟶ T)
    (h : DoldKan.DegeneraciesVanish ((coefficientBarObjIso k A M n).hom ≫ f)) :
    normalizationLevelMap k A M n ≫ normalizationDescAt k A M n f h = f := by
  let P : ModuleCat.{max u v w} k := (nativeNormalizedComplex k A M).X n
  let p : chainLevel k A M n ⟶ P := (nativeNormalizationProjection k A M).f n
  let q : (coefficientBar k A M).obj (op ⦋n⦌) ⟶ P :=
    (NormalizedQuotient.projection (coefficientBar k A M)).f n
  let d : P ⟶ T := NormalizedQuotient.descAt (coefficientBar k A M) n
    ((coefficientBarObjIso k A M n).hom ≫ f) h
  have hp : p = (coefficientBarObjIso k A M n).inv ≫ q :=
    nativeNormalizationProjection_f k A M n
  have hq : q ≫ d = (coefficientBarObjIso k A M n).hom ≫ f :=
    NormalizedQuotient.projection_f_descAt (coefficientBar k A M) n
      ((coefficientBarObjIso k A M n).hom ≫ f) h
  have hs : normalizationLevelMap k A M n ≫ normalizedLevelSection k A M n = p :=
    normalizationLevelMap_section k A M n
  change normalizationLevelMap k A M n ≫ (normalizedLevelSection k A M n ≫ d) = f
  calc
    normalizationLevelMap k A M n ≫ (normalizedLevelSection k A M n ≫ d) =
        (normalizationLevelMap k A M n ≫ normalizedLevelSection k A M n) ≫ d :=
      (Category.assoc _ _ _).symm
    _ = p ≫ d :=
      congrArg (fun a : chainLevel k A M n ⟶ P => a ≫ d) hs
    _ = ((coefficientBarObjIso k A M n).inv ≫ q) ≫ d :=
      congrArg (fun a : chainLevel k A M n ⟶ P => a ≫ d) hp
    _ = (coefficientBarObjIso k A M n).inv ≫ (q ≫ d) := Category.assoc _ _ _
    _ = (coefficientBarObjIso k A M n).inv ≫
        ((coefficientBarObjIso k A M n).hom ≫ f) :=
      congrArg (fun a : (coefficientBar k A M).obj (op ⦋n⦌) ⟶ T =>
        (coefficientBarObjIso k A M n).inv ≫ a) hq
    _ = f := Iso.inv_hom_id_assoc _ f

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let f:C_n→T kill the unit degeneracies. Every g:N_n→T
with g π_n=f equals the induced degreewise descent f̄. -/
theorem normalizationDescAt_unique (n : ℕ) {T : ModuleCat.{max u v w} k}
    (f : chainLevel k A M n ⟶ T)
    (h : DoldKan.DegeneraciesVanish ((coefficientBarObjIso k A M n).hom ≫ f))
    (g : normalizedChainLevel k A M n ⟶ T)
    (hg : normalizationLevelMap k A M n ≫ g = f) :
    g = normalizationDescAt k A M n f h := by
  apply (cancel_epi (normalizationLevelMap k A M n)).1
  exact hg.trans (normalizationLevelMap_descAt k A M n f h).symm

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
For f:C_n→T annihilating unit degeneracies, the induced map
satisfies f̄(m ⊗ tprod([a_i]))=f(m ⊗ tprod(a_i)). -/
theorem normalizationDescAt_tmul_tprod (n : ℕ) {T : ModuleCat.{max u v w} k}
    (f : chainLevel k A M n ⟶ T)
    (h : DoldKan.DegeneraciesVanish ((coefficientBarObjIso k A M n).hom ≫ f))
    (m : M) (a : Fin n → A) :
    (normalizationDescAt k A M n f h).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k (fun i => (unitSubmodule k A).mkQ (a i))) =
      f.hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) := by
  let q : M ⊗[k] TensorPower k n A →ₗ[k]
      M ⊗[k] TensorPower k n (quotientCarrier k A) :=
    (normalizationLevelMap k A M n).hom
  let d : M ⊗[k] TensorPower k n (quotientCarrier k A) →ₗ[k] T :=
    (normalizationDescAt k A M n f h).hom
  have hf : d.comp q = f.hom :=
    congrArg (fun g : chainLevel k A M n ⟶ T => g.hom)
      (normalizationLevelMap_descAt k A M n f h)
  have hq : q (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      m ⊗ₜ[k] PiTensorProduct.tprod k (fun i => (unitSubmodule k A).mkQ (a i)) :=
    normalizationLevelMap_tmul_tprod k A M n m a
  exact (congrArg (fun x : M ⊗[k] TensorPower k n (quotientCarrier k A) => d x)
    hq.symm).trans (DFunLike.congr_fun hf (m ⊗ₜ[k] PiTensorProduct.tprod k a))

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Let L be a k-module chain complex and f:C_*(A,M)→L a
chain map with f_{n+1}σ_i=0 for every unit degeneracy.
In the coefficient simplicial-bar coordinates, each f_n also
annihilates all degree-n simplicial degeneracies. -/
theorem nativeNormalizationDesc_degeneraciesVanish
    {L : ChainComplex (ModuleCat.{max u v w} k) ℕ}
    (f : chainComplex k A M ⟶ L)
    (h : ∀ n (i : Fin (n + 1)), degeneracy k A M n i ≫ f.f (n + 1) = 0)
    (n : ℕ) :
    DoldKan.DegeneraciesVanish (X := coefficientBar k A M) (n := n)
      ((((chainComplexIso k A M).inv ≫ f).f n) :
        (coefficientBar k A M).obj (op ⦋n⦌) ⟶ L.X n) := by
  change DoldKan.DegeneraciesVanish
    ((coefficientBarObjIso k A M n).hom ≫ (f.f n : chainLevel k A M n ⟶ L.X n))
  cases n with
  | zero =>
      exact (DoldKan.degeneraciesVanish_zero_iff_true (X := coefficientBar k A M)
        ((coefficientBarObjIso k A M 0).hom ≫
          (f.f 0 : chainLevel k A M 0 ⟶ L.X 0))).2 True.intro
  | succ n =>
      apply (DoldKan.degeneraciesVanish_succ_iff (X := coefficientBar k A M) (n := n)
        ((coefficientBarObjIso k A M (n + 1)).hom ≫
          (f.f (n + 1) : chainLevel k A M (n + 1) ⟶ L.X (n + 1)))).2
      intro i
      let fₙ : chainLevel k A M (n + 1) ⟶ L.X (n + 1) := f.f (n + 1)
      change (coefficientBar k A M).σ i ≫
        ((coefficientBarObjIso k A M (n + 1)).hom ≫ fₙ) = 0
      have hσ : (coefficientBarObjIso k A M n).hom ≫ degeneracy k A M n i =
          (coefficientBar k A M).σ i ≫ (coefficientBarObjIso k A M (n + 1)).hom :=
        coefficientBarObjIso_hom_degeneracy k A M n i
      have hf : degeneracy k A M n i ≫ fₙ = 0 := h n i
      calc
        (coefficientBar k A M).σ i ≫
            ((coefficientBarObjIso k A M (n + 1)).hom ≫ fₙ) =
            ((coefficientBar k A M).σ i ≫
              (coefficientBarObjIso k A M (n + 1)).hom) ≫ fₙ :=
          (Category.assoc _ _ _).symm
        _ = ((coefficientBarObjIso k A M n).hom ≫ degeneracy k A M n i) ≫ fₙ :=
          congrArg (fun a : (coefficientBar k A M).obj (op ⦋n⦌) ⟶
            chainLevel k A M (n + 1) => a ≫ fₙ) hσ.symm
        _ = (coefficientBarObjIso k A M n).hom ≫ (degeneracy k A M n i ≫ fₙ) :=
          Category.assoc _ _ _
        _ = (coefficientBarObjIso k A M n).hom ≫ 0 :=
          congrArg (fun a : chainLevel k A M n ⟶ L.X (n + 1) =>
            (coefficientBarObjIso k A M n).hom ≫ a) hf
        _ = 0 := Limits.comp_zero

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
Every chain map f:C_*(A,M)→L annihilating the unit-insertion
degeneracies induces a chain map f̄:N_*(A,M)→L. -/
def normalizationDesc {L : ChainComplex (ModuleCat.{max u v w} k) ℕ}
    (f : chainComplex k A M ⟶ L)
    (h : ∀ n (i : Fin (n + 1)), degeneracy k A M n i ≫ f.f (n + 1) = 0) :
    normalizedChainComplex k A M ⟶ L :=
  (normalizationIso k A M).inv ≫ NormalizedQuotient.desc (coefficientBar k A M)
    ((chainComplexIso k A M).inv ≫ f)
    (nativeNormalizationDesc_degeneraciesVanish k A M f h)

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
For a chain map f killing unit degeneracies, its normalized
descent satisfies f̄ π=f as a square of chain maps. -/
@[reassoc]
theorem normalizationProjection_desc {L : ChainComplex (ModuleCat.{max u v w} k) ℕ}
    (f : chainComplex k A M ⟶ L)
    (h : ∀ n (i : Fin (n + 1)), degeneracy k A M n i ≫ f.f (n + 1) = 0) :
    normalizationProjection k A M ≫ normalizationDesc k A M f h = f := by
  let K₀ : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
    (alternatingFaceMapComplex (ModuleCat.{max u v w} k)).obj (coefficientBar k A M)
  let Q : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
    NormalizedQuotient.obj (coefficientBar k A M)
  let c : chainComplex k A M ≅ K₀ := chainComplexIso k A M
  let e : Q ≅ normalizedChainComplex k A M := normalizationIso k A M
  let p : K₀ ⟶ Q := NormalizedQuotient.projection (coefficientBar k A M)
  let f₀ : K₀ ⟶ L := c.inv ≫ f
  let hd : ∀ n, DoldKan.DegeneraciesVanish (X := coefficientBar k A M) (n := n)
      (f₀.f n) := nativeNormalizationDesc_degeneraciesVanish k A M f h
  let d : Q ⟶ L := NormalizedQuotient.desc (coefficientBar k A M) f₀ hd
  have hp : p ≫ d = f₀ :=
    NormalizedQuotient.projection_desc (coefficientBar k A M) f₀ hd
  change ((c.hom ≫ p) ≫ e.hom) ≫ (e.inv ≫ d) = f
  calc
    ((c.hom ≫ p) ≫ e.hom) ≫ (e.inv ≫ d) =
        (c.hom ≫ p) ≫ (e.hom ≫ (e.inv ≫ d)) := Category.assoc _ _ _
    _ = (c.hom ≫ p) ≫ d :=
      congrArg (fun a : Q ⟶ L => (c.hom ≫ p) ≫ a) (e.hom_inv_id_assoc d)
    _ = c.hom ≫ (p ≫ d) := Category.assoc _ _ _
    _ = c.hom ≫ f₀ := congrArg (fun a : K₀ ⟶ L => c.hom ≫ a) hp
    _ = f := c.hom_inv_id_assoc f

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
For a chain map f killing unit degeneracies, the degree-n map
of its normalized descent satisfies f̄_n π_n=f_n. -/
@[reassoc]
theorem normalizationLevelMap_desc_f {L : ChainComplex (ModuleCat.{max u v w} k) ℕ}
    (f : chainComplex k A M ⟶ L)
    (h : ∀ n (i : Fin (n + 1)), degeneracy k A M n i ≫ f.f (n + 1) = 0) (n : ℕ) :
    normalizationLevelMap k A M n ≫ (normalizationDesc k A M f h).f n = f.f n := by
  let p : chainLevel k A M n ⟶ normalizedChainLevel k A M n :=
    (normalizationProjection k A M).f n
  let d : normalizedChainLevel k A M n ⟶ L.X n := (normalizationDesc k A M f h).f n
  have hp : p = normalizationLevelMap k A M n := normalizationProjection_f k A M n
  have hc : p ≫ d = (f.f n : chainLevel k A M n ⟶ L.X n) :=
    congrArg (fun g : chainComplex k A M ⟶ L =>
      (g.f n : chainLevel k A M n ⟶ L.X n)) (normalizationProjection_desc k A M f h)
  exact (congrArg (fun a : chainLevel k A M n ⟶ normalizedChainLevel k A M n => a ≫ d)
    hp).symm.trans hc

omit [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M]
  [SMulCommClass k Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module A M] [Module Aᵐᵒᵖ M] in
/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
At any lift height ℓ, let θ_C and θ_N identify coefficient-only
lifts with whole-tensor lifts. The tensor quotient square is
θ_N π_{U^ℓ M}=U^ℓ(π_M) θ_C. -/
@[reassoc]
theorem normalizationLevelMap_coefficientLift (n : ℕ) :
    normalizationLevelMap k A (ULift.{z} M) n ≫
        (normalizedCoefficientLiftEquiv k A M n).toModuleIso.hom =
      (coefficientLiftEquiv k A M n).toModuleIso.hom ≫
        (ModuleCat.uliftFunctor.{z, max u v w} k).map (normalizationLevelMap k A M n) := by
  apply ModuleCat.hom_ext
  apply tensorPower_ext
  intro m a
  obtain ⟨m⟩ := m
  change normalizedCoefficientLiftEquiv k A M n
      ((normalizationLevelMap k A (ULift.{z} M) n).hom
        (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k a)) =
    ULift.up ((normalizationLevelMap k A M n).hom
      (m ⊗ₜ[k] PiTensorProduct.tprod k a))
  rw [normalizationLevelMap_tmul_tprod, normalizedCoefficientLiftEquiv_tprod,
    normalizationLevelMap_tmul_tprod]

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
At arbitrary additional lift height ℓ, the normalized complex
with coefficient U^ℓ M is chain isomorphic to U^ℓ N_*(A,M).
In each degree this compares U^ℓ M ⊗ Ā^{⊗n} with the whole
lift of M ⊗ Ā^{⊗n}. -/
def normalizedCoefficientLiftComplexIso :
    normalizedChainComplex k A (ULift.{z} M) ≅
      ((ModuleCat.uliftFunctor.{z, max u v w} k).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (normalizedChainComplex k A M) := by
  let F : ModuleCat.{max u v w} k ⥤ ModuleCat.{max u v w z} k :=
    ModuleCat.uliftFunctor.{z, max u v w} k
  let K : ChainComplex (ModuleCat.{max u v w} k) ℕ := normalizedChainComplex k A M
  let L : ChainComplex (ModuleCat.{max u v w z} k) ℕ :=
    normalizedChainComplex k A (ULift.{z} M)
  let R : ChainComplex (ModuleCat.{max u v w} k) ℕ := chainComplex k A M
  let R' : ChainComplex (ModuleCat.{max u v w z} k) ℕ := chainComplex k A (ULift.{z} M)
  let p : R ⟶ K := normalizationProjection k A M
  let p' : R' ⟶ L := normalizationProjection k A (ULift.{z} M)
  let r : R' ≅ (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj R :=
    coefficientLiftComplexIso k A M
  let e (n : ℕ) : L.X n ≅ F.obj (K.X n) :=
    (normalizedCoefficientLiftEquiv k A M n).toModuleIso
  have hp (n : ℕ) : p'.f n ≫ (e n).hom = r.hom.f n ≫ F.map (p.f n) := by
    change (normalizationProjection k A (ULift.{z} M)).f n ≫
        (normalizedCoefficientLiftEquiv k A M n).toModuleIso.hom =
      (coefficientLiftEquiv k A M n).toModuleIso.hom ≫
        F.map ((normalizationProjection k A M).f n)
    rw [normalizationProjection_f, normalizationProjection_f]
    exact normalizationLevelMap_coefficientLift k A M n
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro i j hij
  change (e i).hom ≫ F.map (K.d i j) = L.d i j ≫ (e j).hom
  haveI : Epi (p'.f i) := by
    have hq : p'.f i =
        (normalizationLevelMap k A (ULift.{z} M) i : R'.X i ⟶ L.X i) :=
      normalizationProjection_f k A (ULift.{z} M) i
    have hEpi : Epi
        (normalizationLevelMap k A (ULift.{z} M) i : R'.X i ⟶ L.X i) :=
      normalizationLevelMap_epi k A (ULift.{z} M) i
    exact hq.symm ▸ hEpi
  have hr : r.hom.f i ≫ F.map (R.d i j) = R'.d i j ≫ r.hom.f j :=
    r.hom.comm i j
  apply (cancel_epi (p'.f i)).1
  calc
    p'.f i ≫ ((e i).hom ≫ F.map (K.d i j)) =
        (p'.f i ≫ (e i).hom) ≫ F.map (K.d i j) :=
      (Category.assoc _ _ _).symm
    _ = (r.hom.f i ≫ F.map (p.f i)) ≫ F.map (K.d i j) :=
      congrArg (fun a => a ≫ F.map (K.d i j)) (hp i)
    _ = r.hom.f i ≫ F.map (p.f i ≫ K.d i j) := by
      rw [F.map_comp, Category.assoc]
    _ = r.hom.f i ≫ F.map (R.d i j ≫ p.f j) :=
      congrArg (fun a => r.hom.f i ≫ F.map a) (p.comm i j)
    _ = (r.hom.f i ≫ F.map (R.d i j)) ≫ F.map (p.f j) := by
      rw [F.map_comp, Category.assoc]
    _ = (R'.d i j ≫ r.hom.f j) ≫ F.map (p.f j) :=
      congrArg (fun a => a ≫ F.map (p.f j)) hr
    _ = R'.d i j ≫ (r.hom.f j ≫ F.map (p.f j)) := Category.assoc _ _ _
    _ = R'.d i j ≫ (p'.f j ≫ (e j).hom) :=
      congrArg (fun a => R'.d i j ≫ a) (hp j).symm
    _ = (R'.d i j ≫ p'.f j) ≫ (e j).hom := (Category.assoc _ _ _).symm
    _ = (p'.f i ≫ L.d i j) ≫ (e j).hom :=
      congrArg (fun a => a ≫ (e j).hom) (p'.comm i j).symm
    _ = p'.f i ≫ (L.d i j ≫ (e j).hom) := Category.assoc _ _ _

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The degree-n forward map of the normalized coefficient-lift
isomorphism is θ_n:m^↑ ⊗ tprod(a)↦ULift(m ⊗ tprod(a)),
for a:Fin n→Ā. -/
@[simp]
theorem normalizedCoefficientLiftComplexIso_hom_f (n : ℕ) :
    ((normalizedCoefficientLiftComplexIso k A M).hom.f n).hom =
      (normalizedCoefficientLiftEquiv k A M n).toLinearMap := rfl

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The inverse degree-n map of the normalized coefficient-lift
isomorphism is θ_n⁻¹, restoring the lifted coefficient from the
whole normalized tensor lift. -/
@[simp]
theorem normalizedCoefficientLiftComplexIso_inv_f (n : ℕ) :
    ((normalizedCoefficientLiftComplexIso k A M).inv.f n).hom =
      (normalizedCoefficientLiftEquiv k A M n).symm.toLinearMap := rfl

/-- Let k be commutative, A an associative unital k-algebra,
and M a compatible A-bimodule with commuting k-linear actions.
Put C_n=M ⊗[k] A^{⊗n}, Ā=A/span_k{1}, and N_n=M ⊗[k] Ā^{⊗n}.
The coefficient-lift isomorphisms of raw and normalized complexes
satisfy θ_N π_{U^ℓ M}=U^ℓ(π_M) θ_C as a square of
chain maps. -/
@[reassoc]
theorem normalizationProjection_coefficientLift :
    normalizationProjection k A (ULift.{z} M) ≫
        (normalizedCoefficientLiftComplexIso k A M).hom =
      (coefficientLiftComplexIso k A M).hom ≫
        ((ModuleCat.uliftFunctor.{z, max u v w} k).mapHomologicalComplex
          (ComplexShape.down ℕ)).map (normalizationProjection k A M) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (normalizationProjection k A (ULift.{z} M)).f n ≫
      (normalizedCoefficientLiftEquiv k A M n).toModuleIso.hom =
    (coefficientLiftEquiv k A M n).toModuleIso.hom ≫
      (ModuleCat.uliftFunctor.{z, max u v w} k).map
        ((normalizationProjection k A M).f n)
  rw [normalizationProjection_f, normalizationProjection_f]
  exact normalizationLevelMap_coefficientLift k A M n

end CoefficientBar

section Maps

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A] {B : Type z} [Ring B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {N : Type t} [AddCommGroup N] [Module k N]
  [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
  [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]

/-- Let k be commutative, A,B associative unital k-algebras,
and M,N compatible bimodules over A,B. Let g:A→B be a unital
k-algebra homomorphism and f:M→N k-linear with
f(am)=g(a)f(m) and f(ma)=f(m)g(a).
At any additional lift height ℓ, set T=max{u_k,u_A,u_B,u_M,u_N,ℓ}
and lift both coefficient modules to T.
The composite of the lifted raw chain map with target normalization
annihilates every source unit-insertion degeneracy:
π_B F(g,f) σ_i=0. -/
theorem liftedMapAt_normalizationProjection_degeneracy.{s₁, u₁, v₁, z₁, w₁, t₁}
    {k : Type u₁} [CommRing k]
    {A : Type v₁} [Ring A] [Algebra k A]
    {B : Type z₁} [Ring B] [Algebra k B]
    {M : Type w₁} [AddCommGroup M] [Module k M]
    [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    {N : Type t₁} [AddCommGroup N] [Module k N]
    [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
    [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
    [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hleft : ∀ a m, f (a • m) = g a • f m)
    (hright : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
    (n : ℕ) (i : Fin (n + 1)) :
    degeneracy k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n i ≫
      (liftedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁} g.toNonUnitalAlgHom f hleft hright ≫
        normalizationProjection k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N)).f (n + 1) = 0 := by
  let r : chainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) (n + 1) ⟶
      chainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) (n + 1) :=
    (liftedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁} g.toNonUnitalAlgHom f hleft hright).f (n + 1)
  let p : chainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) (n + 1) ⟶
      normalizedChainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) (n + 1) :=
    (normalizationProjection k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N)).f (n + 1)
  let q : chainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) (n + 1) ⟶
      normalizedChainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) (n + 1) :=
    normalizationLevelMap k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) (n + 1)
  have hp : p = q := normalizationProjection_f k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) (n + 1)
  have hz : degeneracy k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n i ≫ (r ≫ q) = 0 := by
    apply ModuleCat.hom_ext
    apply tensorPower_ext
    intro m a
    change q.hom (r.hom
      ((degeneracy k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n i).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k a))) = 0
    have hd : (degeneracy k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n i).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
        m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildInsertOne i a) :=
      degeneracy_tprod k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n i m a
    have hr : r.hom (m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildInsertOne i a)) =
        ULift.up (f m.down) ⊗ₜ[k] PiTensorProduct.tprod k
          (fun j => g ((hochschildInsertOne i a) j)) :=
      liftedMapAt_f_tprod.{u₁, v₁, z₁, w₁, t₁, s₁}
        g.toNonUnitalAlgHom f hleft hright (n + 1) m (hochschildInsertOne i a)
    have hq : q.hom (ULift.up (f m.down) ⊗ₜ[k] PiTensorProduct.tprod k
        (fun j => g ((hochschildInsertOne i a) j))) = 0 :=
      normalizationLevelMap_unit_factor k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N)
        (n + 1) (ULift.up (f m.down)) _ i (by simp [hochschildInsertOne])
    exact (congrArg (fun x : ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N ⊗[k]
        TensorPower k (n + 1) B => q.hom x)
      ((congrArg (fun x : ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M ⊗[k]
        TensorPower k (n + 1) A => r.hom x) hd).trans hr)).trans hq
  change degeneracy k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n i ≫ (r ≫ p) = 0
  exact (congrArg (fun a : chainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) (n + 1) ⟶
    normalizedChainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) (n + 1) =>
      degeneracy k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n i ≫ (r ≫ a)) hp).trans hz

/-- Let k be commutative, A,B associative unital k-algebras,
and M,N compatible bimodules over A,B. Let g:A→B be a unital
k-algebra homomorphism and f:M→N k-linear with
f(am)=g(a)f(m) and f(ma)=f(m)g(a).
At any additional lift height ℓ, set T=max{u_k,u_A,u_B,u_M,u_N,ℓ}
and lift both coefficient modules to T.
The raw algebra/coefficient map descends to a chain map
N_*(A,U^T M)→N_*(B,U^T N) between the normalized tensor complexes. -/
def normalizedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁}
    {k : Type u₁} [CommRing k]
    {A : Type v₁} [Ring A] [Algebra k A]
    {B : Type z₁} [Ring B] [Algebra k B]
    {M : Type w₁} [AddCommGroup M] [Module k M]
    [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    {N : Type t₁} [AddCommGroup N] [Module k N]
    [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
    [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
    [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hleft : ∀ a m, f (a • m) = g a • f m)
    (hright : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m) :
    normalizedChainComplex k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) ⟶
      normalizedChainComplex k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) :=
  normalizationDesc k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M)
    (liftedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁} g.toNonUnitalAlgHom f hleft hright ≫
      normalizationProjection k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N))
    (liftedMapAt_normalizationProjection_degeneracy.{s₁, u₁, v₁, z₁, w₁, t₁}
      g f hleft hright)

/-- Let k be commutative, A,B associative unital k-algebras,
and M,N compatible bimodules over A,B. Let g:A→B be a unital
k-algebra homomorphism and f:M→N k-linear with
f(am)=g(a)f(m) and f(ma)=f(m)g(a).
At any additional lift height ℓ, set T=max{u_k,u_A,u_B,u_M,u_N,ℓ}
and lift both coefficient modules to T.
The induced normalized map F̄(g,f) satisfies
F̄(g,f) π_A=π_B F(g,f)
as a square of chain maps at the common height T. -/
@[reassoc]
theorem normalizationProjection_normalizedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁}
    {k : Type u₁} [CommRing k]
    {A : Type v₁} [Ring A] [Algebra k A]
    {B : Type z₁} [Ring B] [Algebra k B]
    {M : Type w₁} [AddCommGroup M] [Module k M]
    [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    {N : Type t₁} [AddCommGroup N] [Module k N]
    [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
    [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
    [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hleft : ∀ a m, f (a • m) = g a • f m)
    (hright : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m) :
    normalizationProjection k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) ≫
        normalizedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁} g f hleft hright =
      liftedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁} g.toNonUnitalAlgHom f hleft hright ≫
        normalizationProjection k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) :=
  normalizationProjection_desc k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M)
    (liftedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁} g.toNonUnitalAlgHom f hleft hright ≫
      normalizationProjection k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N))
    (liftedMapAt_normalizationProjection_degeneracy.{s₁, u₁, v₁, z₁, w₁, t₁}
      g f hleft hright)

/-- Let k be commutative, A,B associative unital k-algebras,
and M,N compatible bimodules over A,B. Let g:A→B be a unital
k-algebra homomorphism and f:M→N k-linear with
f(am)=g(a)f(m) and f(ma)=f(m)g(a).
At any additional lift height ℓ, set T=max{u_k,u_A,u_B,u_M,u_N,ℓ}
and lift both coefficient modules to T.
On a normalized tensor representative, the induced degree-n map
sends ULift(m) ⊗ tprod([a_i]) to
ULift(f(m)) ⊗ tprod([g(a_i)]). -/
theorem normalizedMapAt_f_tmul_tprod.{s₁, u₁, v₁, z₁, w₁, t₁}
    {k : Type u₁} [CommRing k]
    {A : Type v₁} [Ring A] [Algebra k A]
    {B : Type z₁} [Ring B] [Algebra k B]
    {M : Type w₁} [AddCommGroup M] [Module k M]
    [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    {N : Type t₁} [AddCommGroup N] [Module k N]
    [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
    [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
    [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hleft : ∀ a m, f (a • m) = g a • f m)
    (hright : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
    (n : ℕ) (m : M) (a : Fin n → A) :
    ((normalizedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁} g f hleft hright).f n).hom
        (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i => (unitSubmodule k A).mkQ (a i))) =
      ULift.up (f m) ⊗ₜ[k] PiTensorProduct.tprod k
        (fun i => (unitSubmodule k B).mkQ (g (a i))) := by
  let p : chainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n ⟶
      normalizedChainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n :=
    normalizationLevelMap k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n
  let q : chainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n ⟶
      normalizedChainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n :=
    normalizationLevelMap k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n
  let r : chainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n ⟶
      chainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n :=
    (liftedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁} g.toNonUnitalAlgHom f hleft hright).f n
  let d : normalizedChainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n ⟶
      normalizedChainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n :=
    (normalizedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁} g f hleft hright).f n
  let p' : chainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n ⟶
      normalizedChainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n :=
    (normalizationProjection k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M)).f n
  let q' : chainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n ⟶
      normalizedChainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n :=
    (normalizationProjection k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N)).f n
  have hp : p' = p := normalizationProjection_f k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n
  have hq : q' = q := normalizationProjection_f k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n
  have hc : p' ≫ d = r ≫ q' :=
    congrArg (fun φ : chainComplex k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) ⟶
        normalizedChainComplex k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) =>
      (φ.f n : chainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n ⟶
        normalizedChainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n))
      (normalizationProjection_normalizedMapAt.{s₁, u₁, v₁, z₁, w₁, t₁} g f hleft hright)
  have hmap : p ≫ d = r ≫ q :=
    (congrArg (fun φ : chainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n ⟶
      normalizedChainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n => φ ≫ d) hp).symm.trans
      (hc.trans (congrArg (fun φ : chainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n ⟶
        normalizedChainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n => r ≫ φ) hq))
  have hf : d.hom.comp p.hom = q.hom.comp r.hom :=
    congrArg (fun φ : chainLevel k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M) n ⟶
      normalizedChainLevel k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N) n => φ.hom) hmap
  have hpx : p.hom (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k
        (fun i => (unitSubmodule k A).mkQ (a i)) :=
    normalizationLevelMap_tmul_tprod k A (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M)
      n (ULift.up m) a
  have hrx : r.hom (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      ULift.up (f m) ⊗ₜ[k] PiTensorProduct.tprod k (fun i => g (a i)) :=
    liftedMapAt_f_tprod.{u₁, v₁, z₁, w₁, t₁, s₁}
      g.toNonUnitalAlgHom f hleft hright n (ULift.up m) a
  have hqx : q.hom (ULift.up (f m) ⊗ₜ[k] PiTensorProduct.tprod k (fun i => g (a i))) =
      ULift.up (f m) ⊗ₜ[k] PiTensorProduct.tprod k
        (fun i => (unitSubmodule k B).mkQ (g (a i))) :=
    normalizationLevelMap_tmul_tprod k B (ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N)
      n (ULift.up (f m)) (fun i => g (a i))
  exact (congrArg (fun x : ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} M ⊗[k]
      TensorPower k n (quotientCarrier k A) => d.hom x) hpx.symm).trans
    ((DFunLike.congr_fun hf (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k a)).trans
      ((congrArg (fun x : ULift.{max u₁ v₁ z₁ w₁ t₁ s₁} N ⊗[k]
        TensorPower k n B => q.hom x) hrx).trans hqx))
end Maps

end ModuleCat.Algebra.Hochschild
