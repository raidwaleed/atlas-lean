/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureSeries
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.Ring

open scoped NumberField
open Finset PowerSeries

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {K k ι : Type*} [Field K] [NumberField K] [Field k] {l : ℕ} [CharP k l]

private theorem atom_residue (hl : l ≠ 0) (z : 𝓞 K) (e : ℤ) (n : ℕ) (φ : 𝓞 K →+* k) :
    ∃ b : 𝓞 K, (b : K) = (l : K) ^ n * n.factorial * coeff n (atom l (z : K) e) ∧
      φ b = (-((e : k) * φ z)) ^ n := by
  refine ⟨(∏ j ∈ range n, ((e : 𝓞 K) - j * (l : 𝓞 K))) * (-z) ^ n, ?_, ?_⟩
  · change algebraMap (𝓞 K) K _ = _
    rw [scaled_atom hl]
    simp only [map_mul, map_prod, map_sub, map_intCast, map_natCast, map_neg, map_pow]
  · simp only [map_mul, map_prod, map_sub, map_intCast, map_natCast, map_neg, map_pow,
      CharP.cast_eq_zero k l, mul_zero, sub_zero, prod_const, card_range, ← mul_pow, mul_neg]

-- Scaling by lⁿ·n! turns a Cauchy product into a binomial convolution.
omit [CharP k l] in
private theorem mul_residue (φ : 𝓞 K →+* k) {f g : PowerSeries K} {x y : k}
    (hf : ∀ i, ∃ b : 𝓞 K, (b : K) = (l : K) ^ i * i.factorial * coeff i f ∧ φ b = x ^ i)
    (hg : ∀ i, ∃ b : 𝓞 K, (b : K) = (l : K) ^ i * i.factorial * coeff i g ∧ φ b = y ^ i)
    (n : ℕ) : ∃ b : 𝓞 K, (b : K) = (l : K) ^ n * n.factorial * coeff n (f * g) ∧
      φ b = (x + y) ^ n := by
  choose a ha ha' using hf
  choose b hb hb' using hg
  refine ⟨∑ i ∈ range (n + 1), a i * b (n - i) * (n.choose i : 𝓞 K), ?_, ?_⟩
  · change algebraMap (𝓞 K) K _ = _
    rw [map_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i f * coeff j g), mul_sum]
    apply sum_congr rfl
    intro i hi
    have hin := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [map_mul, map_natCast]
    change (a i : K) * (b (n - i) : K) * (n.choose i : K) = _
    have hfac : (n.choose i : K) * i.factorial * (n - i).factorial = (n.factorial : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    rw [ha, hb, ← hfac]
    conv_rhs => lhs; lhs; rw [← Nat.add_sub_of_le hin, pow_add]
    ring
  · simp only [map_sum, map_mul, map_natCast, ha', hb', add_pow]

-- Reduction of the scaled product coefficient is a power of the linear coefficient.
public theorem F_residue [Fintype ι] (hl : l ≠ 0) {z : ι → K}
    (hz : ∀ i, IsIntegral ℤ (z i)) (e : ι → ℤ) (n : ℕ) (φ : 𝓞 K →+* k) :
    ∃ b : 𝓞 K, (b : K) = (l : K) ^ n * n.factorial * coeff n (F l z e) ∧
      φ b = (-(∑ i, (e i : k) * φ ⟨z i, hz i⟩)) ^ n := by
  classical
  unfold F
  induction (univ : Finset ι) using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ n => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, neg_add]
    exact mul_residue φ (fun j ↦ atom_residue hl ⟨z i, hz i⟩ (e i) j φ) ih n

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
