/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_IsDiscreteValuationRing_charpoly_mulLeft_single_slope_of_isAdicComplete.lean`
and
`P2M/Sol/S_IsDiscreteValuationRing_charpoly_mulLeft_single_slope_of_isAdicComplete.lean`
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

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuedField

@[expose] public section


set_option autoImplicit false
universe u

open IsLocalRing Polynomial

namespace P1Arch

variable {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]

namespace HCprime

section Algebra

variable {R : Type*} [CommRing R] {O : Type*} [CommRing O] [Algebra R O] [Module.Free R O]
  [Module.Finite R O]

private theorem aeval_eq_zero_of_aeval_charpoly_mulLeft (a : O) (p : R[X]) (hp : aeval a p = 0)
    (L : Type*) [Field L] [Algebra R L] (x : L) (hx : aeval x (LinearMap.mulLeft R a).charpoly = 0)
      :
    aeval x p = 0 := by
  have hev : Module.End.HasEigenvalue ((LinearMap.mulLeft R a).baseChange L) x := by
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange, IsRoot,
      eval_map_algebraMap]
  rw [← eval_map_algebraMap]
  refine (Module.End.isRoot_of_hasEigenvalue hev).dvd (minpoly.dvd L _ ?_)
  rw [aeval_map_algebraMap]
  change aeval (Module.End.baseChangeHom R L O (Algebra.lmul R O a)) p = 0
  rw [aeval_algHom_apply, aeval_algHom_apply, hp, map_zero, map_zero]

end Algebra

section Normed

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable {L : Type*} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- Let `K` be a complete ultrametric field with a nontrivial norm and `L/K` an algebraic extension.
If `f : K[X]` is monic, splits over `L`, and all its roots in `L` have the same spectral norm
`ρ ≥ 0`, then `‖f.coeff k‖ ^ f.natDegree ≤ ‖f.coeff 0‖ ^ (f.natDegree - k)` for every `k`, with
truncated subtraction. -/
private theorem norm_coeff_pow_le_of_spectralNorm_roots_eq (f : K[X]) (hf : f.Monic)
    (hs : (f.map (algebraMap K L)).Splits) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ α ∈ (f.map (algebraMap K L)).roots, spectralNorm K L α = ρ) (k : ℕ) :
    ‖f.coeff k‖ ^ f.natDegree ≤ ‖f.coeff 0‖ ^ (f.natDegree - k) := by
  obtain hk | rfl | hk := lt_trichotomy k f.natDegree
  · have h0 : ‖f.coeff 0‖ = ρ ^ f.natDegree := by
      rw [← (spectralMulAlgNorm K L).extends_norm, ← coeff_map,
        hs.coeff_zero_eq_prod_roots_of_monic (hf.map _), map_mul, map_pow, map_neg_eq_map, map_one,
        one_pow, one_mul, map_multiset_prod, Multiset.map_congr rfl fun α hα =>
          (spectralMulAlgNorm_def α).trans (hρ α hα), Multiset.map_const',
        Multiset.prod_replicate, ← hs.natDegree_eq_card_roots, natDegree_map]
    have hle : spectralValue f ≤ ρ := by
      classical
      rw [← max_norm_root_eq_spectralValue (f := spectralAlgNorm K L) spectralAlgNorm_isPowMul
        isNonarchimedean_spectralNorm spectralAlgNorm_one f _
        (hs.eq_prod_roots_of_monic (hf.map _))]
      refine ciSup_le fun x => ?_
      split_ifs with hx
      exacts [(hρ x hx).le, hρ0]
    have h := (le_ciSup (spectralValueTerms_bddAbove f) k).trans hle
    rw [spectralValueTerms_of_lt_natDegree f hk, one_div, ← Nat.cast_sub hk.le,
      Real.rpow_inv_le_iff_of_pos (norm_nonneg _) hρ0 (by simpa using hk), Real.rpow_natCast] at h
    rw [h0, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  · simp [hf.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt hk, norm_zero, Nat.sub_eq_zero_of_le hk.le, pow_zero]
    exact pow_le_one₀ le_rfl zero_le_one

end Normed

section Bridge

variable (W)

@[reducible] private noncomputable def adicValuedFrac : Valued (FractionRing W) (WithZero
  (Multiplicative ℤ)) :=
  (IsDiscreteValuationRing.maximalIdeal W).adicValued

attribute [local instance] adicValuedFrac

@[reducible] private noncomputable def rankOneFrac : (Valued.v : Valuation (FractionRing W)
  (WithZero (Multiplicative ℤ))).RankOne :=
  @Valuation.IsRankOneDiscrete.rankOne _ _ _ _ Valued.v
    (IsDiscreteValuationRing.isRankOneDiscrete W (FractionRing W)) 2 one_lt_two

attribute [local instance] rankOneFrac

open scoped Valued

noncomputable example : NontriviallyNormedField (FractionRing W) := inferInstance
example : IsUltrametricDist (FractionRing W) := inferInstance

private theorem integers_fractionRing :
    (Valued.v : Valuation (FractionRing W) (WithZero (Multiplicative ℤ))).Integers W where
  hom_inj := IsFractionRing.injective W (FractionRing W)
  map_le_one := (IsDiscreteValuationRing.maximalIdeal W).valuation_le_one
  exists_of_le_one _ := IsDiscreteValuationRing.exists_lift_of_le_one

/-- If the discrete valuation ring `W` is complete for its maximal-ideal adic topology, then its
fraction field is complete for the uniform structure of the maximal-ideal adic valuation. -/
private theorem completeSpace_fractionRing [IsAdicComplete (maximalIdeal W) W] : CompleteSpace
  (FractionRing W) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  set π : FractionRing W := algebraMap W (FractionRing W) ϖ with hπ
  have hπ1 : ‖π‖ < 1 := Valued.toNormedField.norm_lt_one_iff.mpr
    ((integers_fractionRing W).valuation_irreducible_lt_one hϖ)
  have hmem (z : W) (k : ℕ) : z ∈ (maximalIdeal W ^ k • ⊤ : Submodule W W) ↔
      ‖algebraMap W (FractionRing W) z‖ ≤ ‖π‖ ^ k := by
    rw [smul_eq_mul, Ideal.mul_top, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, (integers_fractionRing W).dvd_iff_le, ← norm_pow, hπ, ← map_pow,
      Valued.toNormedField.norm_le_iff]
  refine Metric.complete_of_convergent_controlled_sequences (fun n => ‖π‖ ^ n)
    (fun n => pow_pos (norm_pos_iff.mpr (by simpa [hπ] using hϖ.ne_zero)) n) fun u hu => ?_
  choose y hy using fun n => IsDiscreteValuationRing.exists_lift_of_le_one
    (Valued.toNormedField.norm_le_one_iff.mp
      (by simpa [dist_eq_norm] using (hu 0 n 0 n.zero_le le_rfl).le : ‖u n - u 0‖ ≤ 1))
  obtain ⟨Lim, hL⟩ := IsPrecomplete.prec (I := maximalIdeal W) inferInstance (f := y)
    fun {m n} hmn => by
      rw [SModEq.sub_mem, hmem, map_sub, hy, hy, sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact (hu m m n le_rfl hmn).le
  refine ⟨u 0 + algebraMap W (FractionRing W) Lim, tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hπ1))⟩
  rw [← sub_sub, ← hy, ← map_sub, ← hmem, ← SModEq.sub_mem]
  exact hL n

end Bridge

section Main

open IsDiscreteValuationRing

attribute [local instance] adicValuedFrac rankOneFrac
open scoped Valued

/-- Let `W` be a discrete valuation ring, complete for its maximal-ideal adic topology, let `O` be a
domain which is a `W`-algebra, free of finite rank `n` as a `W`-module, and let `a ∈ O`. If `χ` is
the characteristic polynomial of multiplication by `a` on `O`, then
`(n - i) · v(χ_0) ≤ n · v(χ_i)` for every `i`, with truncated subtraction and `v` the additive
valuation of `W`. -/
private theorem addVal_charpoly_mulLeft_coeff_zero_le [IsAdicComplete (maximalIdeal W) W]
    (O : Type u) [CommRing O] [IsDomain O] [Algebra W O] [Module.Free W O] [Module.Finite W O] (a :
      O) (i : ℕ) :
    ((Module.finrank W O - i : ℕ) : ℕ∞) * addVal W ((LinearMap.mulLeft W a).charpoly.coeff 0) ≤
      (Module.finrank W O : ℕ∞) * addVal W ((LinearMap.mulLeft W a).charpoly.coeff i) := by
  have := completeSpace_fractionRing W
  let K := FractionRing W
  let L := AlgebraicClosure K
  set χ := (LinearMap.mulLeft W a).charpoly
  have hmon : χ.Monic := LinearMap.charpoly_monic _
  have hint : IsIntegral W a := Algebra.IsIntegral.isIntegral a
  have hmmon := (minpoly.monic hint).map (algebraMap W K)
  have hmirr := ((minpoly.monic hint).irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    (minpoly.irreducible hint)
  have key := norm_coeff_pow_le_of_spectralNorm_roots_eq (L := L) (χ.map (algebraMap W K))
    (hmon.map _) (IsAlgClosed.splits _) (spectralValue_nonneg ((minpoly W a).map (algebraMap W K)))
    (fun α hα => by
      have hχα := (mem_aroots.mp hα).2
      rw [aeval_map_algebraMap] at hχα
      rw [spectralNorm, ← minpoly.eq_of_irreducible_of_monic hmirr _ hmmon]
      rw [aeval_map_algebraMap]
      exact aeval_eq_zero_of_aeval_charpoly_mulLeft a _ (minpoly.aeval W a) L α hχα) i
  rw [hmon.natDegree_map, LinearMap.charpoly_natDegree, coeff_map, coeff_map, ← norm_pow,
    ← norm_pow, ← map_pow (algebraMap W K), ← map_pow (algebraMap W K),
    Valued.toNormedField.norm_le_iff] at key
  simpa only [addVal_pow, nsmul_eq_mul] using
    addVal_le_iff_dvd.mpr ((integers_fractionRing W).dvd_of_le key)

end Main

end HCprime

end P1Arch

/-- **Single-slope bounds for characteristic polynomials over a complete DVR.** Let `W` be a
discrete valuation ring, complete for its maximal-ideal adic topology, with additive valuation `v`
taking values in `ℕ∞` (so `v 0 = ⊤`). Let `O` be a domain which is a `W`-algebra, free of finite
rank `n` as a `W`-module, and let `a ∈ O`. Let `χ` be the characteristic polynomial of
multiplication by `a` on `O`, with coefficients `χ_i`, and let `N(a)` be the norm of `a`.

Then `χ` is monic of degree `n`; for every `i ≤ n` one has `(n - i) · v(N(a)) ≤ n · v(χ_i)` in `ℕ∞`;
and `n · v(N(a)) = n · v(χ_0)`. -/
theorem IsDiscreteValuationRing.charpoly_mulLeft_single_slope_of_isAdicComplete
    {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
    (O : Type u) [CommRing O] [IsDomain O] [Algebra W O] [Module.Free W O] [Module.Finite W O] (a :
      O) :
    (LinearMap.mulLeft W a).charpoly.Monic ∧
    (LinearMap.mulLeft W a).charpoly.natDegree = Module.finrank W O ∧
    (∀ i : ℕ, i ≤ Module.finrank W O →
      ((Module.finrank W O - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal W (Algebra.norm W a) ≤
        (Module.finrank W O : ℕ∞) * IsDiscreteValuationRing.addVal W ((LinearMap.mulLeft W
          a).charpoly.coeff i)) ∧
    ((Module.finrank W O : ℕ∞) * IsDiscreteValuationRing.addVal W (Algebra.norm W a) =
      (Module.finrank W O : ℕ∞) * IsDiscreteValuationRing.addVal W ((LinearMap.mulLeft W
        a).charpoly.coeff 0)) := by
  have hc0 : addVal W (Algebra.norm W a) = addVal W ((LinearMap.mulLeft W a).charpoly.coeff 0) := by
    rw [Algebra.norm_apply, show Algebra.lmul W O a = LinearMap.mulLeft W a from rfl,
      LinearMap.det_eq_sign_charpoly_coeff, addVal_mul, addVal_pow, AddValuation.map_neg,
      addVal_one, nsmul_zero, zero_add]
  rw [hc0]
  exact ⟨LinearMap.charpoly_monic _, LinearMap.charpoly_natDegree _,
    fun i _ => P1Arch.HCprime.addVal_charpoly_mulLeft_coeff_zero_le O a i, rfl⟩
