/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two examples of Ratliff–Rush closure

We use the union of the colons of successive powers, starting at exponent one.
The square-zero example compares it with the largest ideal having the same eventual powers.
The quartic example computes it by testing monomials in two variables.
-/

@[expose] public section

namespace Ideal

section Polynomial

open Polynomial

private lemma square_zero_colons (F : Type*) [CommRing F] [IsDomain F] :
    let Q := Ideal.span ({(X : F[X]) ^ 2} : Set F[X])
    let e := Ideal.Quotient.mk Q X
    let I := Ideal.span {e}
    IsGreatest {J : Ideal (F[X] ⧸ Q) | ∃ n : ℕ, ∀ m ≥ n, J ^ m = I ^ m} I ∧
    (⋃ k ≥ (1 : ℕ), ((I ^ (k + 1)).colon (I ^ k : Ideal _) : Set (F[X] ⧸ Q))) = Set.univ ∧
    ∀ z ∈ I, z ∉ nonZeroDivisors (F[X] ⧸ Q) := by
  intro Q e I
  have he : e ≠ 0 := by
    intro h
    have hd : (X : F[X]) ^ 2 ∣ X := mem_span_singleton.mp (Quotient.eq_zero_iff_mem.mp h)
    simpa using X_pow_dvd_iff.mp hd 1 (by decide)
  have hI : I ^ 2 = ⊥ := by
    unfold I e
    rw [span_singleton_pow, span_singleton_eq_bot, ← map_pow, Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  refine ⟨⟨⟨0, fun _ _ ↦ rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro J ⟨n, hn⟩ z hz
    obtain ⟨f, rfl⟩ := Quotient.mk_surjective z
    have h := Ideal.pow_mem_pow hz (n + 2)
    rw [hn _ (by omega), ← map_pow] at h
    have hz' : Ideal.Quotient.mk Q (f ^ (n + 2)) = 0 := by
      apply Ideal.mem_bot.mp
      rw [← hI]
      exact Ideal.pow_le_pow_right (by omega) h
    have hd : (X : F[X]) ^ 2 ∣ f ^ (n + 2) :=
      mem_span_singleton.mp (Quotient.eq_zero_iff_mem.mp hz')
    exact mem_span_singleton.mpr (map_dvd (Ideal.Quotient.mk Q)
      (prime_X.dvd_of_dvd_pow ((dvd_pow_self X (by decide : 2 ≠ 0)).trans hd)))
  · refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion₂.mpr ⟨2, by decide, ?_⟩
    rw [hI, Submodule.colon_bot]
    exact Submodule.mem_top
  · intro z hz hreg
    apply he
    apply mem_nonZeroDivisors_iff_left.mp hreg
    apply Ideal.mem_bot.mp
    rw [← hI, sq]
    exact Ideal.mul_mem_mul hz (mem_span_singleton_self e)

/-- Over a field `F`, let `e` be the class of `X` in `F[X]/(X²)` and put `I = (e)`.
Of all ideals whose powers agree with those of `I` from some exponent onward, `I` is the
largest. Yet the union of `(I^(k+1) : I^k)` for `k ≥ 1` is the whole ring, and no member of
`I` is a non-zero-divisor.

Source: [M. E. Rossi and I. Swanson, *Notes on the behavior of the Ratliff-Rush filtration*
(introduction, p. 1, square-zero example after the largest-ideal statement)][rossi2002notesv1]
(not read; unverified). -/
theorem nilpotent_colon_union (F : Type*) [Field F] :
    let Q := Ideal.span ({(X : F[X]) ^ 2} : Set F[X])
    let e := Ideal.Quotient.mk Q X
    let I := Ideal.span {e}
    IsGreatest {J : Ideal (F[X] ⧸ Q) | ∃ n : ℕ, ∀ m ≥ n, J ^ m = I ^ m} I ∧
    (⋃ k ≥ (1 : ℕ), ((I ^ (k + 1)).colon (I ^ k : Ideal _) : Set (F[X] ⧸ Q))) = Set.univ ∧
    ∀ z ∈ I, z ∉ nonZeroDivisors (F[X] ⧸ Q) :=
  square_zero_colons F

end Polynomial

section MvPolynomial

open MvPolynomial

private lemma quartic_first_colon (F : Type*) [CommSemiring F] :
    let x := (X (0 : Fin 2) : MvPolynomial (Fin 2) F)
    let y := (X (1 : Fin 2) : MvPolynomial (Fin 2) F)
    let J := Ideal.span {x ^ 4, x ^ 3 * y, x * y ^ 3, y ^ 4}
    idealOfVars (Fin 2) F ^ 4 ≤ (J ^ 2).colon J := by
  intro x y J
  have h₀ : x ^ 4 ∈ J := subset_span (by simp)
  have h₁ : x ^ 3 * y ∈ J := subset_span (by simp)
  have h₃ : x * y ^ 3 ∈ J := subset_span (by simp)
  have h₄ : y ^ 4 ∈ J := subset_span (by simp)
  -- For the missing monomial, test multiplication by each of the four generators.
  have hmid : x ^ 2 * y ^ 2 ∈ (J ^ 2).colon J := by
    rw [show (J ^ 2).colon J = (J ^ 2).colon {x ^ 4, x ^ 3 * y, x * y ^ 3, y ^ 4} from
      Ideal.colon_span]
    refine Submodule.mem_colon.mpr fun z hz ↦ ?_
    change x ^ 2 * y ^ 2 * z ∈ J ^ 2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [show x ^ 2 * y ^ 2 * x ^ 4 = (x ^ 3 * y) ^ 2 by ring]
      exact Ideal.pow_mem_pow h₁ 2
    · rw [show x ^ 2 * y ^ 2 * (x ^ 3 * y) = x ^ 4 * (x * y ^ 3) by ring, sq]
      exact Ideal.mul_mem_mul h₀ h₃
    · rw [show x ^ 2 * y ^ 2 * (x * y ^ 3) = x ^ 3 * y * y ^ 4 by ring, sq]
      exact Ideal.mul_mem_mul h₁ h₄
    · rw [show x ^ 2 * y ^ 2 * y ^ 4 = (x * y ^ 3) ^ 2 by ring]
      exact Ideal.pow_mem_pow h₃ 2
  have hJ : J ≤ (J ^ 2).colon J := by
    rw [sq]
    exact fun _ ha ↦ Submodule.mem_colon.mpr fun _ hb ↦ Ideal.mul_mem_mul ha hb
  rw [pow_idealOfVars_eq_span, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  change a.degree = 4 at ha
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at ha
  change monomial a (1 : F) ∈ (J ^ 2).colon J
  rw [monomial_fin_two, map_one, one_mul]
  change x ^ (a 0) * y ^ (a 1) ∈ (J ^ 2).colon J
  rw [show a 1 = 4 - a 0 by omega]
  have hle : a 0 ≤ 4 := by omega
  interval_cases a 0 <;> norm_num
  · exact hJ h₄
  · exact hJ h₃
  · exact hmid
  · exact hJ h₁
  · exact hJ h₀

private lemma quartic_colon_le (F : Type*) [CommSemiring F] (k : ℕ) :
    let x := (X (0 : Fin 2) : MvPolynomial (Fin 2) F)
    let y := (X (1 : Fin 2) : MvPolynomial (Fin 2) F)
    let J := Ideal.span {x ^ 4, x ^ 3 * y, x * y ^ 3, y ^ 4}
    (J ^ (k + 1)).colon (J ^ k : Ideal _) ≤ idealOfVars (Fin 2) F ^ 4 := by
  intro x y J
  let M := idealOfVars (Fin 2) F
  have hx : x ∈ M := Ideal.subset_span ⟨0, rfl⟩
  have hy : y ∈ M := Ideal.subset_span ⟨1, rfl⟩
  have hJ : J ≤ M ^ 4 := by
    refine Ideal.span_le.mpr fun z hz ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Ideal.pow_mem_pow hx 4
    · rw [pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx 3) hy
    · rw [pow_succ']
      exact Ideal.mul_mem_mul hx (Ideal.pow_mem_pow hy 3)
    · exact Ideal.pow_mem_pow hy 4
  -- Multiplication by X^(4k) preserves each coefficient at its shifted exponent.
  intro f hf
  have h₀ : x ^ 4 ∈ J := Ideal.subset_span (by simp)
  have h : f * (x ^ 4) ^ k ∈ (M ^ 4) ^ (k + 1) :=
    Ideal.pow_right_mono hJ _ (Submodule.mem_colon.mp hf _ (Ideal.pow_mem_pow h₀ k))
  rw [← pow_mul, ← pow_mul] at h
  dsimp only [x] at h
  rw [X_pow_eq_monomial] at h
  refine (mem_pow_idealOfVars_iff' _ _).mpr fun a ha ↦ ?_
  have hdeg : (a + Finsupp.single (0 : Fin 2) (4 * k)).degree < 4 * (k + 1) := by
    rw [map_add, Finsupp.degree_single]
    omega
  simpa only [coeff_mul_monomial, mul_one] using
    (mem_pow_idealOfVars_iff' _ _).mp h _ hdeg

/-- Over a field `F`, the Ratliff–Rush closure of `J = (X⁴, X³Y, XY³, Y⁴)` in `F[X,Y]`,
computed as the union of `(J^(k+1) : J^k)` for `k ≥ 1`, is the fourth power of `(X,Y)`.

Source: [M. E. Rossi and I. Swanson, *Notes on the behavior of the Ratliff-Rush filtration*
(introduction, p. 2, last paragraph, and §1, p. 5, first paragraph)][rossi2002notesv1]
(not read; unverified). -/
theorem quartic_colon_union (F : Type*) [Field F] :
    let x := (X (0 : Fin 2) : MvPolynomial (Fin 2) F)
    let y := (X (1 : Fin 2) : MvPolynomial (Fin 2) F)
    let J := Ideal.span {x ^ 4, x ^ 3 * y, x * y ^ 3, y ^ 4}
    (⋃ k ≥ (1 : ℕ), ((J ^ (k + 1)).colon (J ^ k : Ideal _) : Set (MvPolynomial (Fin 2) F))) =
      ↑(Ideal.span {x, y} ^ 4) := by
  intro x y J
  have hM : idealOfVars (Fin 2) F = Ideal.span {x, y} := by
    unfold idealOfVars
    congr 1
    ext z
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm, x, y]
  rw [← hM]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun k _ ↦ quartic_colon_le F k) ?_
  refine Set.subset_iUnion₂_of_subset 1 le_rfl ?_
  rw [pow_one]
  exact quartic_first_colon F

end MvPolynomial

end Ideal
