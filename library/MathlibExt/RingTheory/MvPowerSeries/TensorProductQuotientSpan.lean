/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_MvPowerSeries_exists_algEquiv_tensorProduct_quotient_span_map_of_X_pow_mem.lean`
and
`P2M/Sol/S_MvPowerSeries_exists_algEquiv_tensorProduct_quotient_span_map_of_X_pow_mem.lean`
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

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.TensorProduct.Maps
import MathlibExt.RingTheory.MvPowerSeries.VariableIdealPower

@[expose] public section


set_option autoImplicit false

universe u v w t

open TensorProduct

namespace TruncBCEngine

open MvPowerSeries

variable {σ : Type w} [Finite σ] {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
variable {ι : Type*}

scoped instance instIsScalarTowerTensorQuot (N : ℕ) :
    IsScalarTower R S (S ⊗[R] (MvPolynomial σ R ⧸ MvPolynomial.idealOfVars σ R ^ N)) :=
  TensorProduct.isScalarTower_left

/-- For a finite index type `σ`, an ideal `I` of power series containing the `N`th power of the
ideal of the variables identifies every power series `q` with its truncation below total
degree `N`. -/
private theorem mk_coe_truncTotal (N : ℕ) (I : Ideal (MvPowerSeries σ R))
    (hI : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ N ≤ I) (q : MvPowerSeries σ R) :
    Ideal.Quotient.mk I ((truncTotal N q : MvPolynomial σ R) : MvPowerSeries σ R) =
      Ideal.Quotient.mk I q := by
  refine (Ideal.Quotient.eq.mpr (hI (mem_pow_span_X_of_coeff_eq_zero N _ fun x hx => ?_))).symm
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hx, sub_self]

/-- The `S`-algebra map from polynomials over the `R`-algebra `S` to the base change of the
power-series quotient by the span of the family `φ`, sending each variable to its class. -/
private noncomputable def polyLift (S : Type v) [CommRing S] [Algebra R S]
    (φ : ι → MvPowerSeries σ R) :
    MvPolynomial σ S →ₐ[S] S ⊗[R] (MvPowerSeries σ R ⧸ Ideal.span (Set.range φ)) :=
  MvPolynomial.aeval fun i => (1 : S) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span (Set.range φ)) (X i)

omit [Finite σ] in
/-- For any family `φ` and any `R`-algebra `S`, `polyLift` sends the image over `S` of a
polynomial `t` over `R` to the class of `t`. -/
private theorem polyLift_map (φ : ι → MvPowerSeries σ R) (t : MvPolynomial σ R) :
    polyLift S φ (MvPolynomial.map (algebraMap R S) t) =
      1 ⊗ₜ[R] Ideal.Quotient.mk _ (t : MvPowerSeries σ R) := by
  have h : MvPolynomial.aeval (fun i => (1 : S) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span (Set.range φ))
      (X i)) = Algebra.TensorProduct.includeRight.comp ((Ideal.Quotient.mkₐ R _).comp
        (MvPolynomial.coeToMvPowerSeries.algHom R)) := MvPolynomial.algHom_ext fun i => by simp
  rw [polyLift, MvPolynomial.aeval_map_algebraMap, h]
  simp

/-- For a finite index type `σ`, an `R`-algebra `S` and a family `φ` whose span contains the `N`th
power of the ideal of the variables (`hN`), the `S`-algebra map that truncates a power series over
`S` below total degree `N` and applies `polyLift`; it induces the inverse of `F`. -/
private noncomputable def G0 (S : Type v) [CommRing S] [Algebra R S] (φ : ι → MvPowerSeries σ R)
    (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ N ≤ Ideal.span (Set.range φ)) :
    MvPowerSeries σ S →ₐ[S] S ⊗[R] (MvPowerSeries σ R ⧸ Ideal.span (Set.range φ)) :=
  (Ideal.Quotient.liftₐ (MvPolynomial.idealOfVars σ S ^ N) (polyLift S φ) fun a ha => by
    rw [MvPolynomial.pow_idealOfVars_eq_span] at ha
    refine (Ideal.span_le (I := RingHom.ker (RingHomClass.toRingHom (polyLift S φ)))).mpr ?_ ha
    rintro _ ⟨y, hy, rfl⟩
    have h : (MvPolynomial.monomial y (1 : R) : MvPowerSeries σ R) ∈ Ideal.span (Set.range φ) :=
      hN (mem_pow_span_X_of_coeff_eq_zero N _ fun x hx => by
        classical
        rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, ite_eq_right]
        rintro rfl
        exact hx.ne hy)
    have := polyLift_map (S := S) φ (MvPolynomial.monomial y 1)
    rwa [MvPolynomial.map_monomial, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr h,
      TensorProduct.tmul_zero] at this).comp ((truncTotalAlgHom σ S N).restrictScalars S)

/-- For a finite index type `σ` and a family `φ` whose span contains the `N`th power of the ideal
of the variables (`hN`), `G0` sends the image over the `R`-algebra `S` of a power series `q`
over `R` to the class of `q`. -/
private theorem G0_map (φ : ι → MvPowerSeries σ R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ N ≤ Ideal.span (Set.range φ))
    (q : MvPowerSeries σ R) :
    G0 S φ N hN (MvPowerSeries.map (algebraMap R S) q) = (1 : S) ⊗ₜ[R] Ideal.Quotient.mk _ q := by
  change polyLift S φ (truncTotal N (MvPowerSeries.map (algebraMap R S) q)) = _
  rw [truncTotal, truncFinset_map, polyLift_map]
  exact congrArg _ (mk_coe_truncTotal N _ hN q)

/-- The comparison map from the base change along `R → S` of the power-series quotient by the span
of the family `φ` to the quotient of power series over `S` by the span of the image family. -/
private noncomputable def F (S : Type v) [CommRing S] [Algebra R S] (φ : ι → MvPowerSeries σ R) :
    S ⊗[R] (MvPowerSeries σ R ⧸ Ideal.span (Set.range φ)) →ₐ[S]
      MvPowerSeries σ S ⧸
        Ideal.span (Set.range fun i => MvPowerSeries.map (algebraMap R S) (φ i)) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _)
    (Ideal.quotientMapₐ _ (mapAlgHom (Algebra.ofId R S)) (Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨i, rfl⟩))) fun _ _ => Commute.all _ _

omit [Finite σ] in
/-- For any family `φ` and any `R`-algebra `S`, the value of `F` on a pure tensor. -/
private theorem F_tmul (φ : ι → MvPowerSeries σ R) (s : S) (q : MvPowerSeries σ R) :
    F S φ (s ⊗ₜ[R] Ideal.Quotient.mk _ q) =
      s • Ideal.Quotient.mk _ (MvPowerSeries.map (algebraMap R S) q) := by
  rw [F, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
  exact (Algebra.smul_def s _).symm

omit [Finite σ] in
/-- For any family `φ` and any `R`-algebra `S`, `F` sends the value of `polyLift` at a polynomial
`t` over `S` to the class of `t`. -/
private theorem F_polyLift (φ : ι → MvPowerSeries σ R) (t : MvPolynomial σ S) :
    F S φ (polyLift S φ t) = Ideal.Quotient.mk _ (t : MvPowerSeries σ S) := by
  have h : (F S φ).comp (polyLift S φ) = (Ideal.Quotient.mkₐ S _).comp
      (MvPolynomial.coeToMvPowerSeries.algHom S) :=
    MvPolynomial.algHom_ext fun i => by simp [polyLift, F_tmul]
  simpa using congr($h t)

end TruncBCEngine

open scoped TensorProduct

open scoped TensorProduct

namespace MvPowerSeries

/-- Base change of a finite power-series quotient: if every `X s ^ N` lies in
the span of the `φ i` for some `N`, then tensoring the quotient with `S`
gives the corresponding quotient of power series over `S`, compatibly with
the canonical maps. -/
public theorem exists_algEquiv_tensorProduct_quotient_span_map_of_X_pow_mem
    {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
    {σ : Type*} [Fintype σ] {ι : Type*} (φ : ι → MvPowerSeries σ R)
    (hN : ∃ N : ℕ, ∀ s : σ, (MvPowerSeries.X s : MvPowerSeries σ R) ^ N ∈
      Ideal.span (Set.range φ)) :
    ∃ e : S ⊗[R] (MvPowerSeries σ R ⧸ Ideal.span (Set.range φ)) ≃ₐ[S]
        (MvPowerSeries σ S ⧸ Ideal.span
          (Set.range fun i => MvPowerSeries.map (algebraMap R S) (φ i))),
      ∀ (s : S) (q : MvPowerSeries σ R),
        e (s ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span (Set.range φ)) q) =
          s • Ideal.Quotient.mk
            (Ideal.span (Set.range fun i => MvPowerSeries.map (algebraMap R S) (φ i)))
            (MvPowerSeries.map (algebraMap R S) q) := by
  classical
  obtain ⟨N, hN⟩ := hN
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => ⟨N, hN i⟩))
    (Submodule.fg_span (Set.finite_range (X : σ → MvPowerSeries σ R)))
  have hM' : Ideal.span (Set.range (X : σ → MvPowerSeries σ S)) ^ M ≤
      Ideal.span (Set.range fun i => MvPowerSeries.map (algebraMap R S) (φ i)) := by
    have := Ideal.map_mono (f := MvPowerSeries.map (σ := σ) (algebraMap R S)) hM
    simpa only [Ideal.map_pow, Ideal.map_span, ← Set.range_comp, Function.comp_def, map_X]
      using this
  refine ⟨AlgEquiv.ofAlgHom (TruncBCEngine.F S φ) (Ideal.Quotient.liftₐ _
    (TruncBCEngine.G0 S φ M hM) fun a ha => ?_) ?_ ?_, TruncBCEngine.F_tmul φ⟩
  · refine (Ideal.span_le (I := RingHom.ker (RingHomClass.toRingHom (TruncBCEngine.G0 S φ M hM)))).mpr ?_ ha
    rintro _ ⟨i, rfl⟩
    exact (TruncBCEngine.G0_map φ M hM (φ i)).trans (by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)),
        TensorProduct.tmul_zero])
  · refine AlgHom.ext fun z => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (TruncBCEngine.F_polyLift φ _).trans (TruncBCEngine.mk_coe_truncTotal M _ hM' q)
  · refine Algebra.TensorProduct.ext' fun s b => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [AlgHom.comp_apply, TruncBCEngine.F_tmul, map_smul]
    exact (congrArg (s • ·) (TruncBCEngine.G0_map φ M hM q)).trans (by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, AlgHom.id_apply])

end MvPowerSeries
