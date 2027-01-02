/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Norm
import MathlibExt.NumberTheory.MinusTwentyThreeNongaloisPrincipalization
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField nonZeroDivisors
open NumberField Ideal Module

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSplit

variable {K : Type} [Field K] [NumberField K]

private lemma cancel_class (P I : (Ideal (𝓞 K))⁰)
    (hP : Subgroup.zpowers (ClassGroup.mk0 P) = ⊤) (hcard : classNumber K = 3) :
    ∃ j : ℕ, j < 3 ∧ Submodule.IsPrincipal (I.val * P.val ^ j) := by
  have hi : (ClassGroup.mk0 I)⁻¹ ∈ Subgroup.zpowers (ClassGroup.mk0 P) := by
    rw [hP]; exact Subgroup.mem_top _
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers.mpr hi)
  have hp3 : ClassGroup.mk0 P ^ 3 = 1 := by
    rw [← hcard, classNumber]
    exact pow_card_eq_one
  refine ⟨n % 3, Nat.mod_lt _ (by decide), ?_⟩
  have h : ClassGroup.mk0 (I * P ^ (n % 3)) = 1 := by
    have hmod : n % 3 ≡ n [MOD 3] := by unfold Nat.ModEq; rw [Nat.mod_mod]
    rw [map_mul, map_pow, pow_eq_pow_of_modEq hmod hp3, hn, mul_inv_cancel]
  exact (ClassGroup.mk0_eq_one_iff (I * P ^ (n % 3)).property).mp h

-- If (u) is an ideal cube, multiplying by a suitable power of a generator of P³
-- makes it the cube of a principal ideal. Here P generates the class group.
private lemma quadratic_cube (hK : finrank ℚ K = 2) {θ : K} (hθ : θ ^ 2 = -23)
    {u : 𝓞 K} (hu : u ≠ 0) {I : Ideal (𝓞 K)} (hI : I ^ 3 = span {u}) :
    ∃ (a : 𝓞 K) (j : ℕ) (v : (𝓞 K)ˣ) (b : 𝓞 K),
      a * (3 - a) = 8 ∧ j < 3 ∧ u * a ^ j = v * b ^ 3 := by
  obtain ⟨w, _, hw, _, hP, _, _, _, hcard, ⟨hp, hgen⟩, _⟩ :=
    minus_twenty_three_nongalois_principalization hK θ hθ
  let P : Ideal (𝓞 K) := span {2, 1 + w}
  have hI0 : I ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 3 ≠ 0), eq_comm, Ideal.zero_eq_bot, span_singleton_eq_bot] at hI
    exact hu hI
  obtain ⟨j, hj, hprincipal⟩ := cancel_class ⟨P, hp⟩ ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
    hgen hcard
  have hJ : Submodule.IsPrincipal (I * P ^ j) := hprincipal
  let b := Submodule.IsPrincipal.generator (I * P ^ j)
  have hpow : span {b ^ 3} = span {u * (1 + w) ^ j} := by
    rw [← span_singleton_pow, show span {b} = I * P ^ j from span_singleton_generator _,
      mul_pow, hI, pow_right_comm P, show P ^ 3 = span {1 + w} from hP,
      span_singleton_pow, span_singleton_mul_span_singleton]
  obtain ⟨v, hv⟩ := span_singleton_eq_span_singleton.mp hpow
  refine ⟨1 + w, j, v, b, ?_, hj, by rw [← hv, mul_comm]⟩
  apply RingOfIntegers.coe_injective
  have hw' : algebraMap (𝓞 K) K w = (1 + θ) / 2 := hw
  rw [map_mul, map_sub, map_ofNat, map_ofNat, map_add, map_one, hw']
  linear_combination -hθ / 4

-- Take the ideal norm to the quadratic subfield first, and then lift the
-- resulting identity back to L.
public lemma norm_cube_twist {L : Type*} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (hK : finrank ℚ K = 2) {θ : K} (hθ : θ ^ 2 = -23)
    {y : 𝓞 L} (hy : y ≠ 0) {J : Ideal (𝓞 L)} (hJ : J ^ 3 = span {y}) :
    ∃ (a : 𝓞 L) (j : ℕ) (v : (𝓞 L)ˣ) (b : 𝓞 L),
      a * (3 - a) = 8 ∧ j < 3 ∧
      algebraMap K L (Algebra.norm K (y : L)) * (a : L) ^ j = ((v : 𝓞 L) : L) * (b : L) ^ 3 := by
  let N := Algebra.intNorm (𝓞 K) (𝓞 L) y
  have hn : algebraMap (𝓞 K) K N = Algebra.norm K (y : L) :=
    Algebra.algebraMap_intNorm (K := K) (L := L) y
  have hn0 : N ≠ 0 := by
    apply (map_ne_zero_iff _ RingOfIntegers.coe_injective).mp
    rw [hn]
    exact Algebra.norm_ne_zero_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hy)
  have hI := congrArg (Ideal.relNorm (𝓞 K)) hJ
  rw [map_pow, Ideal.relNorm_singleton] at hI
  obtain ⟨a, j, v, b, ha, hj, hb⟩ := quadratic_cube hK hθ hn0 hI
  let f := algebraMap (𝓞 K) (𝓞 L)
  let e := algebraMap (𝓞 L) L
  refine ⟨f a, j, Units.map f.toMonoidHom v, f b, ?_, hj, ?_⟩
  · simpa only [map_mul, map_sub, map_ofNat] using congrArg f ha
  have hN : e (f N) = algebraMap K L (Algebra.norm K (y : L)) := by
    rw [← hn, ← IsScalarTower.algebraMap_apply (𝓞 K) K L,
      IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
  change algebraMap K L (Algebra.norm K (y : L)) * e (f a) ^ j = e (f v) * e (f b) ^ 3
  rw [← hN]
  simpa only [map_mul, map_pow] using congrArg e (congrArg f hb)

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSplit
