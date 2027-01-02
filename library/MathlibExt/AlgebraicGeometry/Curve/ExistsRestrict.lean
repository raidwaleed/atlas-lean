/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_AlgebraicCurve_Place_exists_restrict_eq.lean`
and
`P2M/Sol/S_AlgebraicCurve_Place_exists_restrict_eq.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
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

public import MathlibExt.AlgebraicGeometry.Curve.FundamentalIdentityFiber

/-!
# Every place of a subfield lies under a place

This file proves that every place of `F'` lies under a place of a finite extension `M` of `F'`.
The extension need not be separable: the finite separable case is the special case
`[Algebra.IsSeparable F' M]`. The proof first lifts along the separable closure of `F'` in `M`,
using the fundamental identity, and then pulls back along a power of Frobenius, which maps the
purely inseparable top of the extension into the separable closure.

## Main statement

* `AlgebraicCurve.Place.exists_restrict_eq`
-/

namespace CurveGenus.ExistsRestrict

noncomputable section
open _root_.AlgebraicCurve
open _root_.IsDedekindDomain
open scoped Pointwise

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace Place
open _root_.AlgebraicCurve.Place

variable {K F' M : Type*} [Field K] [Field F'] [Field M] [Algebra K F'] [Algebra K M]
  [Algebra F' M] [IsScalarTower K F' M]

end Place
end AlgebraicCurve

open _root_.AlgebraicCurve.Place _root_.CurveGenus.ExistsRestrict.AlgebraicCurve.Place in
/-- Every place of `F'` is the restriction of a place of a finite extension `M`. The extension
need not be separable; the finite separable statement of the adapted source is the special case
`[Algebra.IsSeparable F' M]`. -/
public theorem _root_.AlgebraicCurve.Place.exists_restrict_eq {K F' M : Type*} [Field K]
    [Field F'] [Field M] [Algebra K F'] [Algebra K M] [Algebra F' M] [IsScalarTower K F' M]
    [FiniteDimensional F' M] (w : Place K F') :
    ∃ W : Place K M, W.restrict F' = w := by
  classical
  -- Separable step: lift `w` to the separable closure `S` of `F'` in `M`.
  let S := separableClosure F' M
  have : Algebra.IsSeparable F' S := separableClosure.isSeparable F' M
  obtain ⟨w', hw'⟩ : ∃ W : Place K S, W.restrict F' = w := by
    by_contra hne
    push Not at hne
    have hempty : w.fiberOver S = ∅ :=
      Finset.eq_empty_of_forall_notMem fun W hW => hne W (restrict_eq_of_mem_fiberOver w hW)
    have hsum := sum_ramificationIndex_mul_inertiaDeg_fiberOver (F' := S) w
    rw [hempty, Finset.sum_empty] at hsum
    have hpos : 0 < Module.finrank F' S := Module.finrank_pos
    omega
  -- Purely inseparable step: `x ↦ x ^ q ^ d` maps `M` into `S`; pull `w'` back along it.
  let q := ringExpChar F'
  have : ExpChar F' q := inferInstance
  have : ExpChar M q := expChar_of_injective_algebraMap (algebraMap F' M).injective q
  have : ExpChar S q := expChar_of_injective_algebraMap (algebraMap F' S).injective q
  have : IsPurelyInseparable S M := separableClosure.isPurelyInseparable F' M
  have hq0 : q ≠ 0 := expChar_ne_zero F' q
  let d := Module.finrank S M
  have hpow : ∀ x : M, x ^ q ^ d ∈ S := by
    intro x
    obtain ⟨n, y, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C S q x
    have hroot : x ^ q ^ n = algebraMap S M y := by
      have := minpoly.aeval S x
      rw [hmin] at this
      simpa [sub_eq_zero] using this
    have hdeg : q ^ n ≤ d := by
      have h1 := minpoly.natDegree_le (A := S) x
      rw [hmin, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow] at h1
      exact h1
    rcases Nat.lt_or_ge q 2 with hq | hq
    · have hq1 : q = 1 := by omega
      have : x ^ q ^ n = x := by simp [hq1]
      rw [this] at hroot
      rw [hq1, one_pow, pow_one, hroot]
      exact y.2
    · have hnd : n ≤ d := le_trans (Nat.lt_pow_self (by omega)).le hdeg
      have : x ^ q ^ d = (x ^ q ^ n) ^ q ^ (d - n) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hnd]
      rw [this, hroot, ← map_pow]
      exact (y ^ q ^ (d - n)).2
  let φ : M →+* S := (iterateFrobenius M q d).codRestrict S
    (fun x => by rw [iterateFrobenius_def]; exact hpow x)
  have hφ : ∀ x : M, (φ x : M) = x ^ q ^ d := fun x => by
    simp [φ, iterateFrobenius_def]
  let _ : Algebra M S := φ.toAlgebra
  have : Algebra.IsIntegral M S := by
    constructor
    intro s
    refine ⟨Polynomial.X ^ q ^ d - Polynomial.C (s : M),
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hq0), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    apply Subtype.ext
    change (s : M) ^ q ^ d = (φ (s : M) : M)
    rw [hφ]
  have hmemS : ∀ (O : ValuationSubring F') (f : F') (n : ℕ), n ≠ 0 → (f ^ n ∈ O ↔ f ∈ O) := by
    intro O f n hn
    rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_pow]
    exact pow_le_one_iff hn
  let W : Place K M :=
    { toValuationSubring := w'.toValuationSubring.comap (algebraMap M S)
      algebraMap_mem' := fun a => by
        rw [ValuationSubring.mem_comap]
        have : algebraMap M S (algebraMap K M a) = algebraMap K S (a ^ q ^ d) := by
          apply Subtype.ext
          change (φ (algebraMap K M a) : M) = _
          rw [hφ, map_pow (algebraMap K S), SubmonoidClass.coe_pow]
          rfl
        rw [this]
        exact w'.algebraMap_mem' _
      ne_top' := w'.comap_algebraMap_ne_top (F := M)
      isPrincipalIdealRing' := w'.isPrincipalIdealRing_comap (F := M) }
  refine ⟨W, Place.ext ?_⟩
  ext f
  rw [Place.mem_restrict_iff]
  change algebraMap M S (algebraMap F' M f) ∈ w'.toValuationSubring ↔ _
  have : algebraMap M S (algebraMap F' M f) = algebraMap F' S (f ^ q ^ d) := by
    apply Subtype.ext
    change (φ (algebraMap F' M f) : M) = _
    rw [hφ, map_pow (algebraMap F' S), SubmonoidClass.coe_pow]
    rfl
  rw [this, ← Place.mem_restrict_iff, hw']
  exact hmemS _ f _ (pow_ne_zero _ hq0)

end

end ExistsRestrict

end CurveGenus
