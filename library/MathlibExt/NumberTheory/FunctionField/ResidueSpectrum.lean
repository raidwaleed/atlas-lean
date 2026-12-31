/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueMoments
import MathlibExt.NumberTheory.FiniteFieldLine.LineEstimate
import MathlibExt.NumberTheory.PolynomialCharacterGaussSeries

/-!
# Reciprocal roots for polynomial characters

A bound on one arithmetic progression of moments suffices to control all reciprocal roots,
and hence the prime power moments in every degree.
-/

open Polynomial Finset

namespace MetaMathlibExt.PolynomialCharacter

open FiniteFieldLine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : F[X]}

private lemma cutoff (hm : m.Monic) (χ : MulChar (AdjoinRoot m) ℂ) (hχ : χ ≠ 1) :
    ∀ j ≥ m.natDegree, sliceSum (residueWeight χ) j = 0 := by
  intro j hj
  let inst : Fintype {p : F[X] // p.Monic ∧ p.natDegree = j} :=
    Fintype.subtype (fixedDegreeMonic F j) (fun _ => mem_fixedDegreeMonic)
  exact (sum_subtype (F := inst) (fixedDegreeMonic F j) (fun _ => mem_fixedDegreeMonic)
    (fun f => residueWeight χ f)).trans
    (MathlibExt.NumberTheory.polynomial_character_cutoff m hm χ hχ j hj)

/-- For a nonprincipal complex character modulo a monic polynomial `m` over a finite field
of order `q`, the generating polynomial of its sums over monic polynomials of each degree
is a product of at most `deg m - 1` factors `1 - z X` with `‖z‖ ≤ √q`. The prime power
moment at each positive degree is the negative of the corresponding power sum of the `z`. -/
public theorem character_spectrum (hm : m.Monic) (χ : MulChar (AdjoinRoot m) ℂ) (hχ : χ ≠ 1) :
    ∃ s : Multiset ℂ, s.card ≤ m.natDegree - 1 ∧
      (∀ z ∈ s, ‖z‖ ≤ Real.sqrt (Fintype.card F)) ∧
      (∀ i, (s.map (fun z => 1 - C z * X)).prod.coeff i = sliceSum (residueWeight χ) i) ∧
      ∀ j : ℕ, 0 < j → moment (residueWeight χ) j = -(s.map (· ^ j)).sum := by
  obtain ⟨s, hs, hc, hM⟩ := exists_spectrum_with_coeff (residueWeight χ) (cutoff hm χ hχ)
  obtain ⟨n, hn, C, hC⟩ := moment_progression hm χ hχ
  refine ⟨s, hs, spectrum_bound s hn (c := C) (by positivity) ?_, hc, hM⟩
  intro j hj
  have h := hC j hj
  rwa [hM _ (Nat.mul_pos hn hj), norm_neg] at h

/-- For a nonprincipal complex character modulo any monic `m` over a field of order `q`,
the prime power moment of every positive degree `j` has norm at most `(deg m - 1) (√q)^j`. -/
public theorem norm_moment_le (hm : m.Monic) (χ : MulChar (AdjoinRoot m) ℂ) (hχ : χ ≠ 1)
    (j : ℕ) (hj : 0 < j) : ‖moment (residueWeight χ) j‖ ≤
      ((m.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) ^ j := by
  obtain ⟨s, hs, hb, _, hM⟩ := character_spectrum hm χ hχ
  rw [hM j hj, norm_neg]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  calc
    _ ≤ (s.map fun _ => Real.sqrt (Fintype.card F) ^ j).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun z hz => ?_
      rw [Function.comp_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb z hz) _
    _ = (s.card : ℝ) * Real.sqrt (Fintype.card F) ^ j := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

end MetaMathlibExt.PolynomialCharacter
