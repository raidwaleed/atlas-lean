/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_ValuationSubring_exists_isFrobeniusAt_of_liesOverPrime.lean`,
`P2M/Sol/S_ValuationSubring_exists_isFrobeniusAt_of_liesOverPrime.lean`,
`Theorems/Thm_ValuationSubring_exists_isFrobeniusAt_rat.lean`
and
`P2M/Sol/S_ValuationSubring_exists_isFrobeniusAt_rat.lean`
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

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import MathlibExt.AlgebraicGeometry.EllipticCurve.FrobeniusTrace
public import MathlibExt.RingTheory.Valuation.LiesOverPrime
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Valuation.LocalSubring
import MathlibExt.RingTheory.Valuation.IntegralRepresentation

/-!
# Existence of Frobenius elements at places of `AlgebraicClosure ℚ`

Every valuation subring of `AlgebraicClosure ℚ` lying over a rational prime
`q` admits an automorphism over `ℚ` that is Frobenius at `q`, and for every
prime there is such a valuation subring.
-/

@[expose] public section

open scoped Pointwise

namespace ValuationSubring.FrobeniusExistsAux

local notation "ℚ̄" => AlgebraicClosure ℚ

local notation "ℤ̄" => integralClosure ℤ (AlgebraicClosure ℚ)

private theorem coe_mem (A : ValuationSubring ℚ̄) (b : ℤ̄) : (b : ℚ̄) ∈ A := by
  obtain ⟨y, hy⟩ :=
    (IsIntegrallyClosed.isIntegral_iff (R := A) (K := ℚ̄)).mp (IsIntegral.tower_top b.2)
  rw [← hy]
  exact y.2

private noncomputable def toPlace (A : ValuationSubring ℚ̄) : ℤ̄ →+* A :=
  ((Subalgebra.val ℤ̄).toRingHom).codRestrict A.toSubring (coe_mem A)

private theorem coe_toPlace (A : ValuationSubring ℚ̄) (b : ℤ̄) :
    (toPlace A b : ℚ̄) = b :=
  rfl

private noncomputable def center (A : ValuationSubring ℚ̄) : Ideal ℤ̄ :=
  Ideal.comap (toPlace A) (IsLocalRing.maximalIdeal A)

private theorem mem_center_iff {A : ValuationSubring ℚ̄} {b : ℤ̄} :
    b ∈ center A ↔ (b : ℚ̄) ∈ A.nonunits := by
  rw [center, Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff, coe_toPlace]

private instance center_isPrime (A : ValuationSubring ℚ̄) : (center A).IsPrime :=
  Ideal.comap_isPrime _ _

private theorem center_under {q : ℕ} (hq : q.Prime) {A : ValuationSubring ℚ̄}
    (hA : A.LiesOverPrime q) : (center A).under ℤ = Ideal.span {(q : ℤ)} := by
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine (hmax.eq_of_le ?_ ?_).symm
  · exact Ideal.comap_ne_top _ (Ideal.IsPrime.ne_top inferInstance)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change algebraMap ℤ ℤ̄ (q : ℤ) ∈ center A
    rw [mem_center_iff]
    have : ((algebraMap ℤ ℤ̄ (q : ℤ) : ℤ̄) : ℚ̄) = (q : ℚ̄) := by
      rw [map_natCast]; rfl
    rw [this]
    exact hA

private theorem mem_smul_nonunits_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {τ : L ≃ₐ[K] L} {A : ValuationSubring L} {x : L} :
    x ∈ (τ • A).nonunits ↔ τ.symm x ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
  simp [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.aut_inv]

private theorem le_of_forall_notMem_nonunits {q : ℕ} (hq : q.Prime)
    {V W : ValuationSubring ℚ̄} (hV : V.LiesOverPrime q)
    (h : ∀ s : ℤ̄, (s : ℚ̄) ∉ V.nonunits → (s : ℚ̄) ∉ W.nonunits) : V ≤ W := by
  intro x hx
  obtain ⟨x', s, hs, hxs⟩ :=
    ValuationSubring.exists_integral_mul_eq_of_liesOverPrime V hq hV x hx
  have hsW : (s : ℚ̄) ∉ W.nonunits := h s hs
  rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hsW
  obtain ⟨hs0, hsinv⟩ := hsW
  rw [(eq_mul_inv_iff_mul_eq₀ hs0).mpr hxs]
  exact W.mul_mem _ _ (coe_mem W x') hsinv

private theorem smul_eq_of_smul_center_eq {q : ℕ} (hq : q.Prime) {A : ValuationSubring ℚ̄}
    (hA : A.LiesOverPrime q) {g : ℚ̄ ≃ₐ[ℚ] ℚ̄} (hg : g • center A = center A) :
    g • A = A := by
  classical
  have key : ∀ s : ℤ̄, (s : ℚ̄) ∈ (g • A).nonunits ↔ (s : ℚ̄) ∈ A.nonunits := by
    intro s
    rw [mem_smul_nonunits_iff, ← mem_center_iff (A := A), ← hg,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_center_iff]
    have : ((g⁻¹ • s : ℤ̄) : ℚ̄) = g.symm s := by
      rw [integralClosure.coe_smul, AlgEquiv.smul_def, AlgEquiv.aut_inv]
    rw [this]
  have hgA : (g • A).LiesOverPrime q := by
    change (q : ℚ̄) ∈ (g • A).nonunits
    rw [mem_smul_nonunits_iff, map_natCast]
    exact hA
  apply le_antisymm
  · exact le_of_forall_notMem_nonunits hq hgA fun s hs => fun h => hs ((key s).mpr h)
  · exact le_of_forall_notMem_nonunits hq hA fun s hs => fun h => hs ((key s).mp h)

end ValuationSubring.FrobeniusExistsAux

namespace AlgebraicClosure

local notation "ℚ̄" => AlgebraicClosure ℚ

local notation "ℤ̄" => integralClosure ℤ (AlgebraicClosure ℚ)

-- The Frobenius `x ↦ x ^ q` is an automorphism over `𝔽_q` of `ℤ̄ ⧸ Q`, for a prime `Q` of the
-- integral closure `ℤ̄` of `ℤ` in `ℚ̄` lying over a rational prime `q`.
-- (Generalized from the center of a valuation subring to any such prime, and made public.)
public theorem exists_algEquiv_quotient_frobenius {q : ℕ} (hq : q.Prime)
    (Q : Ideal (ℤ̄)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(q : ℤ)})] :
    ∃ f : (ℤ̄ ⧸ Q) ≃ₐ[ℤ ⧸ Ideal.span {(q : ℤ)}]
        (ℤ̄ ⧸ Q),
      ∀ b : ℤ̄,
        f (Ideal.Quotient.mk Q b) = (Ideal.Quotient.mk Q b) ^ q := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : (Ideal.span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q (Ideal.span {(q : ℤ)})
  let _ := Ideal.Quotient.field (Ideal.span {(q : ℤ)})
  let _ := Ideal.Quotient.field Q
  let _ := Fintype.ofFinite (ℤ ⧸ Ideal.span {(q : ℤ)})
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ Ideal.span {(q : ℤ)}) (ℤ̄ ⧸ Q),
    fun b => ?_⟩
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ← Nat.card_eq_fintype_card,
    Int.card_ideal_quot]

-- `Gal(ℚ̄/ℚ)` acts continuously on `ℤ̄` (with the discrete topology) with invariants `ℤ`, so the
-- stabilizer of a prime `Q` of `ℤ̄` over `q` surjects onto `Aut((ℤ̄ ⧸ Q)/(ℤ ⧸ q))`.
-- (Extracted from the proof of `ValuationSubring.exists_isFrobeniusAt_of_liesOverPrime`.)
public theorem stabilizerHom_surjective_rat (q : ℕ)
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(q : ℤ)})] :
    Function.Surjective (Ideal.Quotient.stabilizerHom Q (Ideal.span {(q : ℤ)})
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
  classical
  have : IsGalois ℚ (AlgebraicClosure ℚ) := by
    have h : @IsGalois ℚ _ (AlgebraicClosure ℚ) _ (AlgebraicClosure.instAlgebra ℚ) :=
      inferInstance
    exact h
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := by
    have h : @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _
        (AlgebraicClosure.instAlgebra ℚ) := inferInstance
    exact Algebra.isAlgebraic_iff_isIntegral.mp h
  let _ : TopologicalSpace (integralClosure ℤ (AlgebraicClosure ℚ)) := ⊥
  have : DiscreteTopology (integralClosure ℤ (AlgebraicClosure ℚ)) := ⟨rfl⟩
  have : ContinuousSMul (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (integralClosure ℤ (AlgebraicClosure ℚ)) := by
    refine continuousSMul_iff_stabilizer_isOpen.mpr fun b => ?_
    convert stabilizer_isOpen_of_isIntegral (K := ℚ) (b : AlgebraicClosure ℚ) using 2
    ext g
    exact Subtype.ext_iff
  have : IsFractionRing (integralClosure ℤ (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) :=
    have := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)
      (C := AlgebraicClosure ℚ)).mpr inferInstance
    integralClosure.isFractionRing_of_algebraic
      ((injective_iff_map_eq_zero _).mp (algebraMap ℤ (AlgebraicClosure ℚ)).injective_int)
  have : IsGaloisGroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ℤ
      (integralClosure ℤ (AlgebraicClosure ℚ)) :=
    .of_isFractionRing _ _ _ ℚ (AlgebraicClosure ℚ)
  exact Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (Ideal.span {(q : ℤ)}) Q

end AlgebraicClosure

namespace ValuationSubring

open FrobeniusExistsAux

/-- Every valuation subring of `AlgebraicClosure ℚ` lying over a rational
prime `q` admits an automorphism over `ℚ` that is Frobenius at `q` for it. -/
public theorem exists_isFrobeniusAt_of_liesOverPrime {q : ℕ} (hq : q.Prime)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q) :
    ∃ φ : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), A.IsFrobeniusAt φ q := by
  classical
  have : (center A).LiesOver (Ideal.span {(q : ℤ)}) := ⟨(center_under hq hA).symm⟩
  obtain ⟨f, hf⟩ := AlgebraicClosure.exists_algEquiv_quotient_frobenius hq (center A)
  obtain ⟨g, hg⟩ := AlgebraicClosure.stabilizerHom_surjective_rat q (center A) f
  have hgQ : (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) • center A = center A := g.2
  have hgA : (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) • A = A :=
    smul_eq_of_smul_center_eq hq hA hgQ
  have hgD : (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ∈
      A.decompositionSubgroup ℚ := MulAction.mem_stabilizer_iff.mpr hgA
  refine ⟨g, hgD, ?_⟩
  let ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+* IsLocalRing.ResidueField A :=
    (IsLocalRing.residue A).comp (toPlace A)
  have hψ : ∀ b : integralClosure ℤ (AlgebraicClosure ℚ),
      ψ ((g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) • b) = ψ b ^ q := by
    intro b
    have h1 : Ideal.Quotient.mk (center A) (g • b) = Ideal.Quotient.mk (center A) (b ^ q) := by
      rw [map_pow, ← hf b, ← hg, Ideal.Quotient.stabilizerHom_apply]
    rw [← map_pow, ← sub_eq_zero, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (Ideal.Quotient.eq.mp h1)
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨x', s, hs, hxs⟩ :=
    ValuationSubring.exists_integral_mul_eq_of_liesOverPrime A hq hA a a.2
  set d : A.decompositionSubgroup ℚ := ⟨g, hgD⟩
  have hψs : ψ s ≠ 0 := fun h0 =>
    hs (mem_center_iff.mp ((IsLocalRing.residue_eq_zero_iff (toPlace A s)).mp h0))
  have e1 : IsLocalRing.residue A a * ψ s = ψ x' :=
    (map_mul (IsLocalRing.residue A) a (toPlace A s)).symm.trans
      (congrArg (IsLocalRing.residue A) (Subtype.ext hxs))
  have e2 : IsLocalRing.residue A (d • a) *
      ψ ((g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) • s) =
      ψ ((g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) • x') :=
    (map_mul (IsLocalRing.residue A) (d • a) (toPlace A (g • s))).symm.trans
      (congrArg (IsLocalRing.residue A) (Subtype.ext ((map_mul
        (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (a : AlgebraicClosure ℚ) s).symm.trans
          (congrArg (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) hxs))))
  rw [hψ s, hψ x', ← e1, mul_pow] at e2
  have hcancel := mul_right_cancel₀ (pow_ne_zero q hψs) e2
  change d • IsLocalRing.residue A a = (IsLocalRing.residue A a) ^ q
  have : d • (IsLocalRing.residue A a) = IsLocalRing.residue A (d • a) :=
    (IsLocalRing.ResidueField.residue_smul (A.decompositionSubgroup ℚ) d a).symm
  exact this.trans hcancel

/-- For every prime `ℓ` there is a valuation subring of `AlgebraicClosure ℚ`
lying over `ℓ`, together with an automorphism over `ℚ` that is Frobenius at
`ℓ` for it. -/
public theorem exists_isFrobeniusAt_rat (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ ∧
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ := by
  classical
  let O : Subalgebra ℤ (AlgebraicClosure ℚ) := integralClosure ℤ (AlgebraicClosure ℚ)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have := Int.ideal_span_isMaximal_of_prime ℓ
  obtain ⟨𝔔, h𝔔max, h𝔔⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) (Ideal.span {(ℓ : ℤ)})
  have hℓ𝔔 : (ℓ : O) ∈ 𝔔 := by
    have h : (ℓ : ℤ) ∈ 𝔔.under ℤ := by
      rw [← h𝔔.over]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_under] using h
  obtain ⟨A, -, h𝔔A⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (A := O.toSubring) 𝔔 h𝔔max.ne_top
  have hA : A.LiesOverPrime ℓ := by
    have h : ((ℓ : O) : AlgebraicClosure ℚ) ∈ A.nonunits := h𝔔A ⟨(ℓ : O), hℓ𝔔, rfl⟩
    exact h
  obtain ⟨φ, hφ⟩ := exists_isFrobeniusAt_of_liesOverPrime hℓ A hA
  exact ⟨A, hA, φ, hφ⟩

end ValuationSubring
