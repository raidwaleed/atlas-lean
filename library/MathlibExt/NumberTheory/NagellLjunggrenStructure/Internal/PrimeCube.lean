/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeSelect
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeMinor
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeCodePhases
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureContradiction
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Ring.GeomSum

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

-- The displayed geometric-sum equation already forces p to divide X - 1.
-- Keep the divisibility hypothesis in the ramified case for clarity.
public theorem no_pure_ramified {p l X W : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p)
    (hl : l = 3 ∨ l = 5) (hbig : l ^ (3 * p ^ 2) < X) (_hd : p ∣ X - 1)
    (he : (X ^ p - 1) / (X - 1) = p * W ^ l) : False := by
  have hl' : l.Prime := by rcases hl with rfl | rfl <;> decide
  have : Fact p.Prime := ⟨hp⟩
  have : Fact l.Prime := ⟨hl'⟩
  have hx : 2 ≤ X := (Nat.one_le_pow _ _ hl'.pos).trans_lt hbig
  have hg := (Nat.geomSum_eq hx p).trans he
  have hw : 0 < W := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_pow hl'.ne_zero, mul_zero] at hg
    have hpos := single_le_sum (f := fun i => X ^ i) (s := range p) (fun i _ => Nat.zero_le _)
      (mem_range.mpr hp.pos)
    rw [pow_zero, hg] at hpos
    omega
  have hW : W ^ l ≤ X ^ (p - 1) := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← hg]
    calc
      _ ≤ ∑ _i ∈ range p, X ^ (p - 1) := by
        exact sum_le_sum fun i hi => Nat.pow_le_pow_right (by omega) (by
          have := mem_range.mp hi; omega)
      _ = _ := by simp
  have : NeZero (p : ZMod l) := ⟨fun h => (hl'.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes hl' hp).mpr (by omega))) ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod l)) p
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  obtain ⟨U, σ, Λ, hU, hU1, hneg, hval⟩ := code_phases hp29 hl hx he hζ
  obtain ⟨a, S, V, J, M, hSV, hinj, hN, hS, hM, hMs, hgap⟩ := choose_phases hξ hp29 hl Λ hneg
  obtain ⟨I, j, hI, hj, hrank⟩ := select_series hζ hξ a V hinj hN
  obtain ⟨hs, -, hd, -⟩ := sqrt_bounds hp hp29
  apply pure_contradiction hp hp29 hl hbig hW hw hs hd hζ σ S hS hM hMs hgap
    (fun i => IsCyclotomicExtension.zeta p ℚ K ^ (i : ZMod p).val)
    (fun i => (hζ.isIntegral hp.pos).pow _) _ (fun i => digit (I i))
    (fun i => digit_size (I i)) j hj (fun i => U (I i)) (fun i => hU _) (fun τ i => hU1 τ _)
    (fun k hk i => hval k _ (hSV k hk _ (hI i))) hrank
  intro τ i
  rw [map_pow, norm_pow, (hζ.map_of_injective τ.injective).norm'_eq_one hp.ne_zero, one_pow]

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
