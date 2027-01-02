/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.GaloisDescentFiniteField
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.StdRep
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Descent of Galois-stable semisimple matrix representations over finite fields

* `Matrix.GeneralLinearGroup.exists_conj_map_of_galoisStable`: let `k ⊆ K` be finite fields and
  `φ : G →* GL n K` a semisimple representation isomorphic to `σ ∘ φ` for every automorphism `σ`
  of `K` over `k`. Then `φ` is conjugate to a representation `ρ : G →* GL n k` followed by the
  inclusion `GL n k → GL n K`.

`K^n` is a module over `K ⊗[k] k[G]`, semisimple since its submodules are those of the
`K[G]`-module of `φ`, and the characteristic polynomials of the elements `1 ⊗ a` have coefficients
in `k` since `φ ≅ σ ∘ φ`. The descent of modules
(`IsSemisimpleModule.exists_baseChange_linearEquiv_of_charpoly_mem`) gives `K^n ≅ K ⊗[k] V₀`, and a
`k`-basis of `V₀` gives `ρ`.

## References

* [P. Deligne and J.-P. Serre, *Formes modulaires de poids 1* (the proof of Lemme 6.13,
  p. 523)][deligne1974formes].
* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Definition 2.5.8 and Remark 2.5.9, pp. 39–40, and Corollaries 2.5.13 and
  2.5.14 (a), p. 40.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange
open TensorProduct.BaseChange Polynomial

namespace Matrix.GeneralLinearGroup

variable {k K G n : Type*} [Field k] [Field K] [Algebra k K] [Group G] [Fintype n] [DecidableEq n]

/-- The algebra `k[G]` acting `K`-linearly on `n → K` through `φ : G →* GL n K`, for a field `K`
over a field `k` and a group `G`. -/
private noncomputable def actAlgHom (φ : G →* GL n K) :
    MonoidAlgebra k G →ₐ[k] Module.End K (n → K) :=
  ((Representation.asAlgebraHom ((stdRep n K).comp φ)).restrictScalars k).comp
    (MonoidAlgebra.mapAlgHom G (Algebra.ofId k K))

/- `n → K`, with `k[G]` acting through `φ`. -/
@[nolint unusedArguments]
private abbrev Carrier (_k : Type*) (_φ : G →* GL n K) : Type _ := n → K

namespace Carrier

variable (φ : G →* GL n K)

private noncomputable instance : Module (MonoidAlgebra k G) (Carrier k φ) :=
  Module.compHom (n → K) (actAlgHom (k := k) φ).toRingHom

private theorem smul_def (a : MonoidAlgebra k G) (v : Carrier k φ) :
    a • v = (actAlgHom (k := k) φ a : (n → K) → (n → K)) v :=
  rfl

/-- For a field `K` over a field `k`, a group `G` and `φ : G →* GL n K`, the element `s` of `G` in
`k[G]` acts on `n → K` by the matrix `φ s`. -/
private theorem actAlgHom_single (s : G) :
    actAlgHom (k := k) φ (MonoidAlgebra.single s 1) = Matrix.toLin' (φ s : Matrix n n K) := by
  rw [actAlgHom, AlgHom.comp_apply, MonoidAlgebra.mapAlgHom_single, map_one]
  exact Representation.asAlgebraHom_single_one _ s

private instance : IsScalarTower k (MonoidAlgebra k G) (Carrier k φ) where
  smul_assoc r a v := by
    rw [smul_def, smul_def, map_smul]
    rfl

private instance : SMulCommClass K (MonoidAlgebra k G) (Carrier k φ) where
  smul_comm c a v := (map_smul (actAlgHom (k := k) φ a) c v).symm

attribute [local instance] TensorProduct.Algebra.module TensorProduct.Algebra.isScalarTower_left

/-- For a field `K` over a field `k`, a group `G` and `φ : G →* GL n K` such that the `K[G]`-module
of `(stdRep n K).comp φ` is semisimple, the `K ⊗[k] k[G]`-module `Carrier k φ` is semisimple: it is
the same module through the surjection `K ⊗[k] k[G] → K[G]`. -/
private theorem isSemisimpleModule
    [IsSemisimpleModule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ))] :
    IsSemisimpleModule (K ⊗[k] MonoidAlgebra k G) (Carrier k φ) := by
  let f : K ⊗[k] MonoidAlgebra k G →ₐ[K] MonoidAlgebra K G :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) (MonoidAlgebra.mapAlgHom G (Algebra.ofId k K))
      fun c a => Algebra.commutes c _
  have hf (c : K) (a : MonoidAlgebra k G) :
      f (c ⊗ₜ a) = c • MonoidAlgebra.mapAlgHom G (Algebra.ofId k K) a :=
    (Algebra.TensorProduct.lift_tmul ..).trans (Algebra.smul_def ..).symm
  have : RingHomSurjective f.toRingHom := ⟨fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro ha hb
      exact ⟨x + y, map_add _ _ _⟩
    | single s c => exact ⟨c ⊗ₜ MonoidAlgebra.single s 1, (hf _ _).trans (by simp)⟩⟩
  let e : Carrier k φ →ₛₗ[f.toRingHom] Representation.asModule ((stdRep n K).comp φ) :=
    { (Representation.asModuleEquiv ((stdRep n K).comp φ)).symm.toAddMonoidHom with
      map_smul' := fun u x => by
        change _ = Representation.asAlgebraHom ((stdRep n K).comp φ) (f u) x
        induction u using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, LinearMap.add_apply, ← hu, ← hv, add_smul]; rfl
        | tmul c a => rw [TensorProduct.Algebra.smul_def, hf, map_smul]; rfl }
  exact (e.isSemisimpleModule_iff_of_bijective (LinearEquiv.bijective _)).2 ‹_›

/- The matrices of the elements of `k[G]`. -/
private noncomputable def matAlgHom : MonoidAlgebra k G →ₐ[k] Matrix n n K :=
  (LinearMap.toMatrixAlgEquiv'.toAlgHom.restrictScalars k).comp (actAlgHom φ)

private theorem toLinearMap_one_tmul (a : MonoidAlgebra k G) :
    DistribSMul.toLinearMap K (Carrier k φ) ((1 : K) ⊗ₜ[k] a) =
      Matrix.toLin' (matAlgHom (k := k) φ a) := by
  refine LinearMap.ext fun v => ?_
  rw [DistribSMul.toLinearMap_apply, TensorProduct.Algebra.smul_def, one_smul]
  exact congr($((Matrix.toLin'_toMatrix' (actAlgHom (k := k) φ a)).symm) v)

/- The characteristic polynomials of the matrices of `k[G]` have coefficients in `k` when `φ` is
isomorphic to its Galois conjugates. -/
private theorem charpoly_matAlgHom_mem [FiniteDimensional k K] [IsGalois k K]
    (h : ∀ σ : K ≃ₐ[k] K, ∃ g : GL n K, ∀ s : G, map (σ : K →+* K) (φ s) = g * φ s * g⁻¹)
    (a : MonoidAlgebra k G) :
    (matAlgHom (k := k) φ a).charpoly ∈ Set.range (Polynomial.map (algebraMap k K)) := by
  refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ?_)
  refine (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => ?_
  obtain ⟨g, hg⟩ := h σ
  have hM : (σ : K →+* K).mapMatrix (matAlgHom (k := k) φ a) =
      (g : Matrix n n K) * matAlgHom (k := k) φ a * ((g⁻¹ : GL n K) : Matrix n n K) := by
    change (σ : K →ₐ[k] K).mapMatrix _ = _
    induction a using MonoidAlgebra.induction_on with
    | of s =>
      have hs : matAlgHom (k := k) φ (MonoidAlgebra.of k G s) = φ s :=
        (congrArg LinearMap.toMatrix' (actAlgHom_single φ s)).trans (LinearMap.toMatrix'_toLin' _)
      rw [hs]
      simpa using congrArg Units.val (hg s)
    | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add, add_mul]
    | smul r a ha => rw [map_smul, map_smul, ha, mul_smul_comm, smul_mul_assoc]
  have := congrArg (fun M => M.charpoly.coeff i) hM
  rwa [Matrix.coe_units_inv, Matrix.charpoly_units_conj, RingHom.mapMatrix_apply,
    Matrix.charpoly_map, Polynomial.coeff_map] at this

end Carrier

open Carrier in
attribute [local instance] TensorProduct.Algebra.module TensorProduct.Algebra.isScalarTower_left in
/-- **Descent of a Galois-stable semisimple representation over a finite field.** Let `k ⊆ K` be
finite fields, `G` a group and `φ : G → GL n K` a semisimple representation: every subspace of
`n → K` stable under all `φ s` has a stable complement, that is, the `K[G]`-module of
`(stdRep n K).comp φ` is semisimple. Suppose that `φ` is isomorphic to `σ ∘ φ` for every
automorphism `σ` of `K` over `k`: for each `σ` some `g ∈ GL n K` has `σ (φ s) = g φ(s) g⁻¹` for
every `s ∈ G`. Then `φ` is realizable over `k`: there are a representation `ρ : G → GL n k` and
`g ∈ GL n K` such that `φ(s) = g ρ(s) g⁻¹` for every `s ∈ G`, with `ρ(s)` viewed in `GL n K`.

Source: [P. Deligne and J.-P. Serre, *Formes modulaires de poids 1* (the proof of Lemme 6.13,
p. 523)][deligne1974formes]; G. Wiese, *Galois Representations*, lecture notes, Universität
Duisburg-Essen, 2008, version of 13 February 2012, Definition 2.5.8, pp. 39–40, for
realizability. -/
theorem exists_conj_map_of_galoisStable [Finite k] [Finite K] (φ : G →* GL n K)
    [IsSemisimpleModule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ))]
    (h : ∀ σ : K ≃ₐ[k] K, ∃ g : GL n K, ∀ s : G, map (σ : K →+* K) (φ s) = g * φ s * g⁻¹) :
    ∃ (ρ : G →* GL n k) (g : GL n K), ∀ s : G, φ s = g * map (algebraMap k K) (ρ s) * g⁻¹ := by
  classical
  have : FiniteDimensional k K := inferInstance
  have : IsSemisimpleModule (K ⊗[k] MonoidAlgebra k G) (Carrier k φ) := isSemisimpleModule φ
  obtain ⟨V₀, _, _, _, _, _, ⟨e⟩⟩ :=
    IsSemisimpleModule.exists_baseChange_linearEquiv_of_charpoly_mem (k := k) (K := K)
      (A := MonoidAlgebra k G) (V := Carrier k φ) ⊤
      fun a => by
        rw [← Module.End.charpoly_eq_of_linearEquiv (K := K) (Submodule.topEquiv).symm,
          toLinearMap_one_tmul, Matrix.charpoly_toLin']
        exact charpoly_matAlgHom_mem φ h a
  -- the isomorphism `K ⊗[k] V₀ ≅ K^n` and bases
  let E : K ⊗[k] V₀ ≃ₗ[K] (n → K) := (e.trans Submodule.topEquiv).restrictScalars K
  have hdim : Module.finrank k V₀ = Fintype.card n := by
    rw [← Module.finrank_baseChange (R := K), E.finrank_eq, Module.finrank_fintype_fun_eq_card]
  let b₀ : Module.Basis n k V₀ :=
    (Module.finBasisOfFinrankEq k V₀ hdim).reindex (Fintype.equivFin n).symm
  let B : Module.Basis n K (n → K) := (Algebra.TensorProduct.basis K b₀).map E
  -- the representation `ρ` on `k^n`
  let act := Representation.ofModule' (k := k) (G := G) V₀
  let ρ : G →* GL n k := ((LinearMap.toMatrixAlgEquiv b₀).toMonoidHom.comp act).toHomUnits
  let g : GL n K := ⟨(Pi.basisFun K n).toMatrix B, B.toMatrix (Pi.basisFun K n),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
  refine ⟨ρ, g, fun s => Units.ext ?_⟩
  -- `E` carries the action of `s` on `K ⊗[k] V₀` to `φ s`
  have hE : E.symm.toLinearMap ∘ₗ Matrix.toLin' (φ s : Matrix n n K) ∘ₗ E.toLinearMap =
      (act s).baseChange K := by
    refine LinearMap.ext fun y => E.symm_apply_eq.2 ?_
    have hy : (act s).baseChange K y = ((1 : K) ⊗ₜ[k] MonoidAlgebra.single s (1 : k)) • y := by
      induction y using TensorProduct.inductionOn with
      | tmul c v => simp [act, Representation.ofModule', TensorProduct.BaseChange.tmul_smul_tmul]
      | add x y hx hy => rw [map_add, smul_add, hx, hy]
    rw [hy]
    change _ = ((e (((1 : K) ⊗ₜ[k] MonoidAlgebra.single s (1 : k)) • y) : Carrier k φ) : n → K)
    rw [map_smul, Submodule.coe_smul, TensorProduct.Algebra.smul_def, one_smul, Carrier.smul_def,
      actAlgHom_single]
    rfl
  have hB : LinearMap.toMatrix B B (Matrix.toLin' (φ s : Matrix n n K)) =
      (LinearMap.toMatrix b₀ b₀ (act s)).map (algebraMap k K) := by
    rw [← LinearMap.toMatrix_baseChange, ← hE]
    rfl
  have := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (Pi.basisFun K n) B
    (Pi.basisFun K n) B (Matrix.toLin' (φ s : Matrix n n K))
  rw [hB, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at this
  exact this.symm

end Matrix.GeneralLinearGroup
