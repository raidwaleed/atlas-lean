/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_PowerSeries_exists_ringEquiv_adicCompletion_quotient_span_X_sub_C.lean`
and
`P2M/Sol/S_PowerSeries_exists_ringEquiv_adicCompletion_quotient_span_X_sub_C.lean`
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

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.AdicCompletion.Noetherian
import MathlibExt.RingTheory.PowerSeries.DVRQuotient

/-!
# The completion of a discrete valuation ring as a power series quotient

For a discrete valuation ring `O` with uniformizer `ϖ`, the `𝔪`-adic
completion of `O` is ring-equivalent to `O⟦X⟧ / (X - ϖ)`, with the
equivalence sending every constant from `O` to the corresponding constant
power series.
-/

@[expose] public section

namespace PowerSeriesAdicCompletionQuotientAux

open PowerSeries IsLocalRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private noncomputable def psum (ϖ : O) (n : ℕ) (F : PowerSeries O) : O :=
  ∑ i ∈ Finset.range n, coeff i F * ϖ ^ i

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem psum_eq_eval_trunc (ϖ : O) (n : ℕ) (F : PowerSeries O) :
    psum ϖ n F = Polynomial.eval₂ (RingHom.id O) ϖ (trunc n F) := by
  rw [eval₂_trunc_eq_sum_range]; rfl

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem psum_add (ϖ : O) (n : ℕ) (F G : PowerSeries O) :
    psum ϖ n (F + G) = psum ϖ n F + psum ϖ n G := by
  simp only [psum, map_add, add_mul, Finset.sum_add_distrib]

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem psum_sub_psum_mem (ϖ : O) {m n : ℕ} (h : n ≤ m) (F : PowerSeries O) :
    psum ϖ m F - psum ϖ n F ∈ Ideal.span {ϖ ^ n} := by
  unfold psum
  rw [← Finset.sum_Ico_eq_sub _ h]
  refine Ideal.sum_mem _ fun i hi => Ideal.mem_span_singleton.mpr ?_
  exact dvd_mul_of_dvd_right (pow_dvd_pow ϖ (Finset.mem_Ico.mp hi).1) _

private theorem mk_pow_zero_eq (x y : O) :
    Ideal.Quotient.mk ((IsLocalRing.maximalIdeal O) ^ 0) x =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal O) ^ 0) y := by
  rw [Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem psum_C (ϖ : O) {n : ℕ} (hn : 1 ≤ n) (o : O) : psum ϖ n (C o) = o := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [psum_eq_eval_trunc, trunc_C, Polynomial.eval₂_C, RingHom.id_apply]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- For a polynomial `p` over a commutative ring `O`, an element `ϖ : O` and a natural
number `n`, truncating `p` below degree `n` preserves its value at `ϖ` modulo `(ϖ ^ n)`. -/
private theorem eval_trunc_sub_eval_mem (ϖ : O) (n : ℕ) (p : Polynomial O) :
    (trunc n (p : PowerSeries O)).eval ϖ - p.eval ϖ ∈ Ideal.span {ϖ ^ n} := by
  have h := psum_sub_psum_mem ϖ (Nat.le_add_right n (p.natDegree + 1)) (p : PowerSeries O)
  rw [psum_eq_eval_trunc, trunc_coe_eq_self (by omega), psum_eq_eval_trunc] at h
  rw [← neg_sub]
  exact neg_mem h

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem psum_mul_sub_mem (ϖ : O) (n : ℕ) (F G : PowerSeries O) :
    psum ϖ n (F * G) - psum ϖ n F * psum ϖ n G ∈ Ideal.span {ϖ ^ n} := by
  have h := eval_trunc_sub_eval_mem ϖ n (trunc n F * trunc n G)
  rw [Polynomial.coe_mul, trunc_trunc_mul_trunc, Polynomial.eval_mul] at h
  simp only [psum_eq_eval_trunc]
  exact h

/-- For an irreducible `ϖ` in the discrete valuation ring `O`, `𝔪 ^ n = (ϖ ^ n)` for every `n`. -/
private theorem maximalIdeal_pow_eq_span (ϖ : O) (hϖ : Irreducible ϖ) (n : ℕ) :
    (IsLocalRing.maximalIdeal O) ^ n = Ideal.span {ϖ ^ n} := by
  simpa only [IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe] using
    (IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe_of_irreducible n hϖ)

private noncomputable def psi (ϖ : O) (hϖ : Irreducible ϖ) (n : ℕ) :
    PowerSeries O →+* O ⧸ (IsLocalRing.maximalIdeal O) ^ n where
  toFun F := Ideal.Quotient.mk _ (psum ϖ n F)
  map_one' := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [← map_one (Ideal.Quotient.mk _)]; exact mk_pow_zero_eq _ _
    · rw [show (1 : PowerSeries O) = C 1 from (map_one C).symm, psum_C ϖ hn, map_one]
  map_mul' F G := by
    rw [← map_mul, Ideal.Quotient.eq, maximalIdeal_pow_eq_span ϖ hϖ]
    exact psum_mul_sub_mem ϖ n F G
  map_zero' := by simp [psum]
  map_add' F G := by rw [psum_add, map_add]

private theorem psi_apply (ϖ : O) (hϖ : Irreducible ϖ) (n : ℕ) (F : PowerSeries O) :
    psi ϖ hϖ n F = Ideal.Quotient.mk _ (psum ϖ n F) := rfl

private theorem psi_compat (ϖ : O) (hϖ : Irreducible ϖ) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal O) hle).comp
      (psi ϖ hϖ n) = psi ϖ hϖ m := by
  ext F
  simp only [RingHom.comp_apply, psi_apply, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq, maximalIdeal_pow_eq_span ϖ hϖ]
  exact psum_sub_psum_mem ϖ hle F

private noncomputable def Phi (ϖ : O) (hϖ : Irreducible ϖ) :
    PowerSeries O →+* AdicCompletion (IsLocalRing.maximalIdeal O) O :=
  AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal O) (psi ϖ hϖ)
    (psi_compat ϖ hϖ)

private theorem evalₐ_Phi (ϖ : O) (hϖ : Irreducible ϖ) (n : ℕ) (F : PowerSeries O) :
    AdicCompletion.evalₐ (IsLocalRing.maximalIdeal O) n (Phi ϖ hϖ F) =
      Ideal.Quotient.mk _ (psum ϖ n F) :=
  AdicCompletion.evalₐ_liftRingHom _ _ _ n F

/-- For an irreducible `ϖ` in the DVR `O`, a power series `F` and an element `x` of the
`𝔪`-adic completion of `O`, `Phi ϖ hϖ F = x` if the class of `psum ϖ n F` in `O ⧸ 𝔪 ^ n`
equals the level-`n` projection of `x` for every `n > 0`. -/
private theorem Phi_eq_of_evalₐ (ϖ : O) (hϖ : Irreducible ϖ) (F : PowerSeries O)
    (x : AdicCompletion (IsLocalRing.maximalIdeal O) O)
    (h : ∀ n, 0 < n → Ideal.Quotient.mk _ (psum ϖ n F) = AdicCompletion.evalₐ _ n x) :
    Phi ϖ hϖ F = x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_Phi]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ 0 x)
    rw [← hy]; exact mk_pow_zero_eq _ _
  · exact h n hn

private theorem Phi_C (ϖ : O) (hϖ : Irreducible ϖ) (o : O) :
    Phi ϖ hϖ (C o) = algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) o := by
  refine Phi_eq_of_evalₐ ϖ hϖ _ _ fun n hn => ?_
  rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, psum_C ϖ hn]

private theorem Phi_X (ϖ : O) (hϖ : Irreducible ϖ) :
    Phi ϖ hϖ X = algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) ϖ := by
  refine Phi_eq_of_evalₐ ϖ hϖ _ _ fun n _ => ?_
  rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq,
    maximalIdeal_pow_eq_span ϖ hϖ, psum_eq_eval_trunc]
  have h := eval_trunc_sub_eval_mem ϖ n Polynomial.X
  rw [Polynomial.coe_X, Polynomial.eval_X] at h
  exact h

private theorem Phi_X_sub_C (ϖ : O) (hϖ : Irreducible ϖ) : Phi ϖ hϖ (X - C ϖ) = 0 := by
  rw [map_sub, Phi_X, Phi_C, sub_self]

private noncomputable def Phibar (ϖ : O) (hϖ : Irreducible ϖ) :
    (PowerSeries O ⧸ Ideal.span {(X : PowerSeries O) - C ϖ}) →+*
      AdicCompletion (IsLocalRing.maximalIdeal O) O :=
  Ideal.Quotient.lift _ (Phi ϖ hϖ) fun F hF => by
    obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton'.mp hF
    rw [map_mul, Phi_X_sub_C, mul_zero]

private theorem Phibar_mk (ϖ : O) (hϖ : Irreducible ϖ) (F : PowerSeries O) :
    Phibar ϖ hϖ (Ideal.Quotient.mk _ F) = Phi ϖ hϖ F := rfl

private theorem Phibar_mk_C (ϖ : O) (hϖ : Irreducible ϖ) (o : O) :
    Phibar ϖ hϖ (Ideal.Quotient.mk _ (C o)) =
      algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) o := by
  rw [Phibar_mk, Phi_C]

private theorem Phi_surjective (ϖ : O) (hϖ : Irreducible ϖ) :
    Function.Surjective (Phi ϖ hϖ) := by
  intro x
  induction x using AdicCompletion.induction_on with
  | h b =>
    have hd : ∀ n : ℕ, ∃ d : O, d * ϖ ^ n = (b : ℕ → O) (n + 1) - (b : ℕ → O) n := by
      intro n
      have h := AdicCompletion.AdicCauchySequence.mk_eq_mk (Nat.le_succ n) b
      rw [Submodule.Quotient.eq] at h
      apply Ideal.mem_span_singleton'.mp
      rw [← maximalIdeal_pow_eq_span ϖ hϖ]
      simpa [smul_eq_mul, Ideal.mul_top] using h
    choose d hd using hd
    refine ⟨C ((b : ℕ → O) 0) + PowerSeries.mk d, ?_⟩
    refine Phi_eq_of_evalₐ ϖ hϖ _ _ fun n hn => ?_
    rw [AdicCompletion.evalₐ_mk, psum_add, psum_C ϖ hn]
    simp only [psum, coeff_mk, hd, Finset.sum_range_sub, add_sub_cancel]

private theorem Phibar_surjective (ϖ : O) (hϖ : Irreducible ϖ) :
    Function.Surjective (Phibar ϖ hϖ) := by
  intro x
  obtain ⟨F, hF⟩ := Phi_surjective ϖ hϖ x
  exact ⟨Ideal.Quotient.mk _ F, hF⟩

private theorem algebraMap_adicCompletion_injective :
    Function.Injective
      (algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O)) := by
  haveI : IsHausdorff (IsLocalRing.maximalIdeal O) O :=
    IsHausdorff.of_isLocalRing _ _ (IsLocalRing.maximalIdeal.isMaximal O).ne_top
  exact AdicCompletion.of_injective (IsLocalRing.maximalIdeal O) O

private theorem injective_of_apply_mk_C (ϖ : O) (hϖ : Irreducible ϖ)
    (Φbar : (PowerSeries O ⧸
        Ideal.span {(PowerSeries.X : PowerSeries O) - PowerSeries.C ϖ}) →+*
      AdicCompletion (IsLocalRing.maximalIdeal O) O)
    (h : ∀ o : O, Φbar (Ideal.Quotient.mk _ (PowerSeries.C o)) =
      algebraMap O _ o) :
    Function.Injective Φbar := by
  obtain ⟨hdom, hdvr, -, hirr⟩ :=
    PowerSeries.isAdicComplete_quotient_span_X_sub_C_of_irreducible ϖ hϖ
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hz0
  obtain ⟨kk, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz0 hirr
  have hpow : Φbar ((Ideal.Quotient.mk _ (PowerSeries.C ϖ)) ^ kk) = 0 := by
    have hu : IsUnit (Φbar
        (u : PowerSeries O ⧸
          Ideal.span {(PowerSeries.X : PowerSeries O) - PowerSeries.C ϖ})) :=
      (Units.isUnit u).map Φbar
    rw [map_mul] at hz
    exact (hu.mul_right_eq_zero).mp hz
  rw [map_pow, h ϖ, ← map_pow] at hpow
  have hzero : (ϖ ^ kk : O) = 0 := by
    apply algebraMap_adicCompletion_injective
    rw [hpow, map_zero]
  exact hϖ.ne_zero (pow_eq_zero_iff'.mp hzero).1

end PowerSeriesAdicCompletionQuotientAux

/-- The `𝔪`-adic completion of a discrete valuation ring `O` is ring
equivalent to `O⟦X⟧ / (X - ϖ)` for a uniformizer `ϖ`, and the equivalence
preserves every constant from `O`. -/
public theorem PowerSeries.exists_ringEquiv_adicCompletion_quotient_span_X_sub_C
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ) :
    ∃ e : AdicCompletion (IsLocalRing.maximalIdeal O) O ≃+*
        (PowerSeries O ⧸ Ideal.span {(PowerSeries.X : PowerSeries O) - PowerSeries.C ϖ}),
      ∀ o : O, e (algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) o) =
        Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries O) - PowerSeries.C ϖ})
          (PowerSeries.C o) := by
  set e₀ := RingEquiv.ofBijective
      (PowerSeriesAdicCompletionQuotientAux.Phibar ϖ hϖ)
    ⟨PowerSeriesAdicCompletionQuotientAux.injective_of_apply_mk_C ϖ hϖ
        (PowerSeriesAdicCompletionQuotientAux.Phibar ϖ hϖ)
        (PowerSeriesAdicCompletionQuotientAux.Phibar_mk_C ϖ hϖ),
      PowerSeriesAdicCompletionQuotientAux.Phibar_surjective ϖ hϖ⟩ with he₀
  refine ⟨e₀.symm, fun o => ?_⟩
  rw [RingEquiv.symm_apply_eq]
  exact (PowerSeriesAdicCompletionQuotientAux.Phibar_mk_C ϖ hϖ o).symm
