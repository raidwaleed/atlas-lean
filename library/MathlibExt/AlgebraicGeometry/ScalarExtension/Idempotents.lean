/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.DirectLimitFG

/-!
# Idempotents after extension of scalars

Specialize a finitely generated ring of coefficients to a finite field extension. The ideal
of coefficients of an idempotent detects whether it vanishes under specialization.
-/

namespace MathlibExt

open scoped TensorProduct
open Algebra.TensorProduct

universe u

-- The coefficients of an idempotent generate an idempotent ideal. Over a Noetherian domain
-- this ideal cannot be both nonzero and contained in a proper ideal.
private theorem idempotent_eq_zero_of_mem_map {R S ι : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] (b : Module.Basis ι R S)
    {I : Ideal R} (hI : I ≠ ⊤) {x : S} (hx : IsIdempotentElem x)
    (h : x ∈ I.map (algebraMap R S)) : x = 0 := by
  let J := Ideal.span (Set.range fun i => b.repr x i)
  have hJ : x ∈ J.map (algebraMap R S) := by
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Ideal.sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
  have coeff {K : Ideal R} (hK : x ∈ K.map (algebraMap R S)) : J ≤ K := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change x ∈ (K.map (algebraMap R S)).restrictScalars R at hK
    rw [← Ideal.smul_top_eq_map] at hK
    refine Submodule.smul_induction_on (p := fun y => b.coord i y ∈ K) hK ?_ ?_
    · intro r hr s _
      rw [map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    · intro y z hy hz
      rw [map_add]
      exact K.add_mem hy hz
  have hJJ : IsIdempotentElem J := by
    refine le_antisymm Ideal.mul_le_right (coeff ?_)
    rw [Ideal.map_mul, ← hx.eq]
    exact Ideal.mul_mem_mul hJ hJ
  rcases (J.isIdempotentElem_iff_eq_bot_or_top (IsNoetherian.noetherian J)).mp hJJ with h0 | h1
  · simpa [h0] using hJ
  · exact (hI (top_unique (h1 ▸ coeff h))).elim

variable {k A : Type u} [Field k] [IsSepClosed k] [CommRing A] [Algebra k A]

-- On idempotents, specialization at a single closed point is injective.
omit [IsSepClosed k] in
private theorem eq_of_specialization {R K : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Algebra k R] [Field K] [Algebra k K]
    (π : R →ₐ[k] K) (hπ : Function.Surjective π) {x y : R ⊗[k] A}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : Algebra.TensorProduct.map π (AlgHom.id k A) x =
      Algebra.TensorProduct.map π (AlgHom.id k A) y) : x = y := by
  let q := Algebra.TensorProduct.map π (AlgHom.id k A)
  have vanish (z : R ⊗[k] A) (hz : IsIdempotentElem z) (hzero : q z = 0) : z = 0 := by
    have hmem : z ∈ RingHom.ker (RingHomClass.toRingHom q) := RingHom.mem_ker.mpr hzero
    rw [show RingHom.ker (RingHomClass.toRingHom q) = _ from
      rTensor_ker (R := k) (C := A) π hπ] at hmem
    exact idempotent_eq_zero_of_mem_map ((Module.Free.chooseBasis k A).baseChange R)
      (RingHom.ker_ne_top (RingHomClass.toRingHom π)) hz hmem
  change q x = q y at h
  have h₁ := vanish (x * (1 - y)) (hx.mul hy.one_sub) (by
    rw [map_mul, map_sub, map_one, h, mul_sub, mul_one, (hy.map q).eq, sub_self])
  have h₂ := vanish (y * (1 - x)) (hy.mul hx.one_sub) (by
    rw [map_mul, map_sub, map_one, h, mul_sub, mul_one, (hy.map q).eq, sub_self])
  rw [mul_sub, mul_one, sub_eq_zero] at h₁ h₂
  exact h₁.trans ((mul_comm _ _).trans h₂.symm)

private theorem descend_finite_type {R : Type u} [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (x : R ⊗[k] A) (hx : IsIdempotentElem x) :
    ∃ a : A, IsIdempotentElem a ∧ (1 : R) ⊗ₜ[k] a = x := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let K := R ⧸ m
  let : Field K := Ideal.Quotient.field m
  let π : R →ₐ[k] K := Ideal.Quotient.mkₐ k m
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k m
  let := Algebra.FiniteType.isNoetherianRing k R
  let := Algebra.FiniteType.of_surjective π hπ
  let := finite_of_finite_type_of_isJacobsonRing k K
  -- Only the residue field, not the original extension, is known to be algebraic.
  let : IsPurelyInseparable k K := Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed
  let q := Algebra.TensorProduct.map π (AlgHom.id k A)
  let c := Algebra.TensorProduct.comm k K A
  obtain ⟨n, hn, a, ha⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct (c (q x))
  rw [((hx.map q).map c).pow_eq hn.ne'] at ha
  change (includeLeft : A →ₐ[k] A ⊗[k] K) a = c (q x) at ha
  have ha' : IsIdempotentElem a := by
    apply includeLeft_injective (A := A) (S := k) (algebraMap k K).injective
    rw [map_mul, ha, ((hx.map q).map c).eq]
  refine ⟨a, ha', eq_of_specialization π hπ (ha'.map (includeRight : A →ₐ[k] R ⊗[k] A)) hx ?_⟩
  apply c.injective
  rw [map_tmul, map_one, AlgHom.id_apply]
  exact ha

/-- Over a separably closed field `k`, the map `a ↦ a ⊗ 1` gives a bijection between the
idempotents of any commutative unital `k`-algebra `A` and those of `A ⊗[k] L` for every field
extension `L/k`. The algebra need not be reduced or finitely generated, and the extension may
be transcendental. -/
public theorem idempotents_descend_separably_closed (L : Type u) [Field L] [Algebra k L] :
    Set.BijOn (fun a : A => a ⊗ₜ[k] (1 : L)) {a | a * a = a} {x | x * x = x} := by
  refine ⟨fun a ha => IsIdempotentElem.map (e := a) ha (includeLeft : A →ₐ[k] A ⊗[k] L),
    (includeLeft_injective (A := A) (S := k) (algebraMap k L).injective).injOn, ?_⟩
  intro e he
  let c := Algebra.TensorProduct.comm k A L
  obtain ⟨R, hR, x, hxe⟩ := TensorProduct.Algebra.exists_of_fg (c e)
  let := (Subalgebra.fg_iff_finiteType R).mp hR
  let j := Algebra.TensorProduct.map R.val (AlgHom.id k A)
  change j x = c e at hxe
  have hj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap R.val.toLinearMap Subtype.val_injective
  have hx : IsIdempotentElem x := by
    apply hj
    rw [map_mul, hxe, (IsIdempotentElem.map he c).eq]
  obtain ⟨a, ha, rfl⟩ := descend_finite_type x hx
  refine ⟨a, ha, c.injective ?_⟩
  rw [← hxe]
  simp [c, j]

private theorem connected_after_extension (hA : ConnectedSpace (PrimeSpectrum A))
    (L : Type u) [Field L] [Algebra k L] : ConnectedSpace (PrimeSpectrum (A ⊗[k] L)) := by
  have h := connectedSpace_iff_clopen.mp hA
  let : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp h.1
  have hne := (includeLeft_injective (A := A) (S := k) (algebraMap k L).injective).nontrivial
  refine connectedSpace_iff_clopen.mpr ⟨PrimeSpectrum.nonempty_iff_nontrivial.mpr hne, ?_⟩
  intro s hs
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
  obtain ⟨a, ha, rfl⟩ := (idempotents_descend_separably_closed (k := k) (A := A) L).surjOn he
  have hD := h.2 _ (PrimeSpectrum.isClopen_iff.mpr ⟨a, ha, rfl⟩)
  let f := algebraMap A (A ⊗[k] L)
  change PrimeSpectrum.comap f ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) = ∅ ∨
    PrimeSpectrum.comap f ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) = Set.univ
  rcases hD with hD | hD <;> simp [hD]

/-- For a commutative unital algebra `A` over a separably closed field `k`, the spectrum stays
connected after every field extension if and only if it is connected over `k`. Connectedness
includes nonemptiness. In particular the tensor product of any two field extensions of `k` has
connected spectrum. -/
public theorem connected_spec_after_field_extension :
    ((∀ (L : Type u) [Field L] [Algebra k L], ConnectedSpace (PrimeSpectrum (A ⊗[k] L))) ↔
      ConnectedSpace (PrimeSpectrum A)) ∧
    ∀ (F L : Type u) [Field F] [Field L] [Algebra k F] [Algebra k L],
      ConnectedSpace (PrimeSpectrum (F ⊗[k] L)) := by
  refine ⟨⟨fun h => ?_, connected_after_extension⟩, fun F L _ _ _ _ =>
    connected_after_extension (k := k) (A := F) inferInstance L⟩
  let e := (Algebra.TensorProduct.rid k k A).toRingEquiv
  exact (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff.mp (h k)

end MathlibExt
