/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# From a sign sequence to phase functions

`fourier_reduction`: if the sums `∑_{1 ≤ k ≤ m} f (k d)` of a sign sequence `f` are all at most `C`
in absolute value, then for every `N` there are finitely many phase functions with nonnegative
weights of sum `1` such that, for all `n ≤ N`, the weighted mean of `|∑_{1 ≤ j ≤ n} g j| ^ 2` is at
most `C ^ 2 + 1`. The argument is that of Section 2 of Tao, The Erdős discrepancy problem (after the
Polymath5 project), without the passage to the limit.

The group is `P → ZMod M` for the primes `P` up to `N` and a large modulus `M`. A point `a` stands
for the integer `d a = ∏ p ^ (a p).val`, and `1 ≤ j ≤ N` acts by adding its exponent vector `b j`.
Away from the few points where an exponent may wrap around, the shifted sums are the sums
`∑_{1 ≤ j ≤ n} f (j * d a)`. Plancherel's formula turns the mean of their squares over `a` into a
weighted mean over the characters `ψ` of the group; the function with the values `ψ (- b j)` at
`j ≥ 1` and `0` at `0` is a phase function.
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Phases
import MathlibExt.Analysis.Fourier.FiniteAbelianDFT
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset
open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted

-- The second moment of shifted sums, through the characters.
private lemma character_moment {G : Type*} [AddCommGroup G] [Fintype G] (F : G → ℂ) (s : Finset ℕ)
    (b : ℕ → G) :
    ∑ a, ‖∑ j ∈ s, F (a + b j)‖ ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ ψ : AddChar G ℂ, (‖dftFun F ψ‖ * ‖∑ j ∈ s, ψ (-b j)‖) ^ 2 := by
  have hdft (ψ : AddChar G ℂ) : dftFun (fun a => ∑ j ∈ s, F (a + b j)) ψ =
      dftFun F ψ * ∑ j ∈ s, ψ (-b j) := by
    have ht (j : ℕ) : dftFun (fun a => F (a + b j)) ψ = ψ (-b j) * dftFun F ψ := by
      simpa only [sub_neg_eq_add] using dftFun_translate F (-b j) ψ
    simp only [mul_comm (dftFun F ψ), sum_mul, ← ht]
    simp only [dftFun, mul_sum]
    exact sum_comm
  have h := dft_plancherel (fun a => ∑ j ∈ s, F (a + b j)) fun a => ∑ j ∈ s, F (a + b j)
  simp only [hdft, Complex.star_def, Complex.conj_mul', norm_mul] at h
  apply Complex.ofReal_injective
  push_cast at h ⊢
  exact h

-- The phase function `j ↦ ψ (- b j)` of a character `ψ` and an additive exponent map `b`.
private noncomputable def charPhase {G : Type*} [AddCommGroup G] (b : ℕ → G)
    (ψ : AddChar G ℂ) : ArithmeticFunction ℂ :=
  ⟨fun j => if j = 0 then 0 else ψ (-b j), by simp⟩

private lemma charPhase_apply {G : Type*} [AddCommGroup G] (b : ℕ → G) (ψ : AddChar G ℂ)
    (j : ℕ) : charPhase b ψ j = if j = 0 then 0 else ψ (-b j) := rfl

private lemma charPhase_isPhase {G : Type*} [AddCommGroup G] [Finite G] (b : ℕ → G)
    (hb : ∀ m n, m ≠ 0 → n ≠ 0 → b (m * n) = b m + b n) (ψ : AddChar G ℂ) :
    IsPhase (charPhase b ψ) := by
  refine ⟨fun m n => ?_, fun n hn => ?_⟩
  · by_cases hm : m = 0
    · simp [charPhase_apply, hm]
    by_cases hn : n = 0
    · simp [charPhase_apply, hn]
    simp only [charPhase_apply, mul_eq_zero, hm, hn, or_self, ite_false, hb m n hm hn, neg_add,
      AddChar.map_add_eq_mul]
  · simp only [charPhase_apply, hn.ne', ite_false]
    exact AddChar.norm_apply ψ (-b n)

-- Count of residues near the top: at most `N` residues `y` mod `M` have `M ≤ y.val + N`.
private lemma top_residues {M : ℕ} [NeZero M] (N : ℕ) :
    (∑ y : ZMod M, if M ≤ y.val + N then (1 : ℝ) else 0) ≤ N := by
  classical
  rw [sum_boole]
  have hsub : (univ.filter fun y : ZMod M => M ≤ y.val + N) ⊆
      (range N).image fun i => ((M - N + i : ℕ) : ZMod M) := by
    intro y hy
    have hy' := (mem_filter.mp hy).2
    have hlt := ZMod.val_lt y
    refine mem_image.mpr ⟨y.val - (M - N), mem_range.mpr (by omega), ?_⟩
    rw [show M - N + (y.val - (M - N)) = y.val by omega, ZMod.natCast_zmod_val]
  exact_mod_cast (card_le_card hsub).trans (card_image_le.trans (card_range N).le)

-- Averaging over translates in one coordinate bounds the points near the top there.
private lemma coordinate_top {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
    (N : ℕ) (p : ι) :
    (M : ℝ) * (∑ a : ι → ZMod M, if M ≤ (a p).val + N then (1 : ℝ) else 0) ≤
      Fintype.card (ι → ZMod M) * N := by
  classical
  let φ : ZMod M → ℝ := fun y => if M ≤ y.val + N then 1 else 0
  have hshift (k : ZMod M) : (∑ a : ι → ZMod M, φ (a p)) = ∑ a : ι → ZMod M, φ (a p + k) := by
    have h := Equiv.sum_comp (Equiv.addRight (Pi.single p k : ι → ZMod M))
      (fun a : ι → ZMod M => φ (a p))
    simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same] at h
    exact h.symm
  have hcount (x : ZMod M) : (∑ k : ZMod M, φ (x + k)) ≤ N := by
    have h := Equiv.sum_comp (Equiv.addLeft x) φ
    simp only [Equiv.coe_addLeft] at h
    rw [h]
    exact top_residues N
  calc (M : ℝ) * (∑ a : ι → ZMod M, φ (a p))
      = ∑ _k : ZMod M, ∑ a : ι → ZMod M, φ (a p) := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    _ = ∑ k : ZMod M, ∑ a : ι → ZMod M, φ (a p + k) := sum_congr rfl fun k _ => hshift k
    _ = ∑ a : ι → ZMod M, ∑ k : ZMod M, φ (a p + k) := sum_comm
    _ ≤ ∑ _a : ι → ZMod M, (N : ℝ) := sum_le_sum fun a _ => hcount (a p)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/- If all sums of a sign sequence along homogeneous progressions are at most `C` in absolute value,
then for every `N` some weighted finite family of phase functions has weighted mean square partial
sums at most `C ^ 2 + 1` up to `N`. -/
theorem fourier_reduction (f : ℕ → ℤ) (hf : ∀ n, f n = 1 ∨ f n = -1) (C : ℝ)
    (hC : ∀ d m : ℕ, 1 ≤ d → 1 ≤ m → |((∑ k ∈ Icc 1 m, f (k * d) : ℤ) : ℝ)| ≤ C) (N : ℕ) :
    ∃ (K : ℕ) (w : Fin K → ℝ) (g : Fin K → ArithmeticFunction ℂ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, IsPhase (g i)) ∧
      ∀ n ≤ N, (∑ i, w i * ‖psum (g i) n‖ ^ 2) ≤ C ^ 2 + 1 := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 1 le_rfl le_rfl)
  let P : Finset ℕ := (range (N + 1)).filter Nat.Prime
  let M : ℕ := P.card * N ^ 3 + N + 1
  have hM : P.card * N ^ 3 + N < M := Nat.lt_succ_self _
  have : NeZero M := ⟨by omega⟩
  -- exponent vectors, the integers they stand for, and the sign function on the group
  let b : ℕ → (P → ZMod M) := fun j p => ((j.factorization p : ℕ) : ZMod M)
  have hb : ∀ m n, m ≠ 0 → n ≠ 0 → b (m * n) = b m + b n := by
    intro m n hm hn
    funext p
    simp [b, Nat.factorization_mul hm hn]
  let d : (P → ZMod M) → ℕ := fun a => ∏ p : P, (p : ℕ) ^ (a p).val
  have hprime (p : P) : (p : ℕ).Prime := (mem_filter.mp p.2).2
  have hd (a : P → ZMod M) : 1 ≤ d a :=
    Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hprime p).ne_zero)
  let F : (P → ZMod M) → ℂ := fun a => (f (d a) : ℂ)
  have hFn (a : P → ZMod M) : ‖F a‖ = 1 := by
    rcases hf (d a) with h | h <;> simp [F, h]
  -- the shift by `j ≤ N` multiplies `d a` by `j` away from the top residues
  have hshift (a : P → ZMod M) (ha : ∀ p, (a p).val + N < M) {j : ℕ} (hj1 : 1 ≤ j)
      (hjN : j ≤ N) : d (a + b j) = j * d a := by
    have hj0 : j ≠ 0 := by omega
    have hval (p : P) : (a p + b j p).val = (a p).val + j.factorization p := by
      have hv : j.factorization p < M := by
        have := Nat.factorization_lt (p : ℕ) hj0
        omega
      have hv' : j.factorization p < N := (Nat.factorization_lt (p : ℕ) hj0).trans_le hjN
      rw [ZMod.val_add, ZMod.val_natCast_of_lt hv, Nat.mod_eq_of_lt (by have := ha p; omega)]
    have hjprod : (∏ p : P, (p : ℕ) ^ j.factorization p) = j := by
      rw [prod_coe_sort P (fun p => p ^ j.factorization p)]
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hj0]
      symm
      refine prod_subset (fun p hp => ?_) (fun p _ hp => ?_)
      · have hpp := Nat.prime_of_mem_primeFactors hp
        exact mem_filter.mpr ⟨mem_range.mpr (by
          have := Nat.le_of_mem_primeFactors hp
          omega), hpp⟩
      · rw [Finsupp.notMem_support_iff.mp (by simpa using hp), pow_zero]
    change (∏ p : P, (p : ℕ) ^ (a p + b j p).val) = j * ∏ p : P, (p : ℕ) ^ (a p).val
    simp only [hval, pow_add, prod_mul_distrib]
    rw [hjprod, mul_comm]
  -- the shifted sums are the discrepancy sums at good points
  let Φ (n : ℕ) (a : P → ZMod M) : ℂ := ∑ j ∈ Icc 1 n, F (a + b j)
  have hgood (n : ℕ) (hn : n ≤ N) (a : P → ZMod M) (ha : ∀ p, (a p).val + N < M) :
      ‖Φ n a‖ ≤ C := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · simp [Φ, h0, hC0]
    have he : Φ n a = ((∑ k ∈ Icc 1 n, f (k * d a) : ℤ) : ℂ) := by
      push_cast
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hjn⟩ := mem_Icc.mp hj
      simp only [F, hshift a ha hj1 (hjn.trans hn)]
    rw [he, Complex.norm_intCast]
    exact hC (d a) n (hd a) hpos
  have hall (n : ℕ) (a : P → ZMod M) : ‖Φ n a‖ ≤ n := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [hFn]
  -- the indicator of the top residues
  let top (a : P → ZMod M) : ℝ := ∑ p : P, if M ≤ (a p).val + N then (1 : ℝ) else 0
  have htop_nonneg (a : P → ZMod M) : 0 ≤ top a :=
    sum_nonneg fun p _ => by split <;> norm_num
  have hpoint (n : ℕ) (hn : n ≤ N) (a : P → ZMod M) :
      ‖Φ n a‖ ^ 2 ≤ C ^ 2 + (N : ℝ) ^ 2 * top a := by
    by_cases ha : ∀ p, (a p).val + N < M
    · have h := pow_le_pow_left₀ (norm_nonneg _) (hgood n hn a ha) 2
      nlinarith [htop_nonneg a, sq_nonneg (N : ℝ)]
    · push Not at ha
      obtain ⟨p, hp⟩ := ha
      have h1 : 1 ≤ top a := by
        have := single_le_sum (f := fun q : P => if M ≤ (a q).val + N then (1 : ℝ) else 0)
          (fun q _ => by split <;> norm_num) (mem_univ p)
        beta_reduce at this
        rw [ite_eq_left hp] at this
        exact this
      have h2 : ‖Φ n a‖ ^ 2 ≤ (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hall n a).trans (by exact_mod_cast hn)) 2
      nlinarith [sq_nonneg C, sq_nonneg (N : ℝ)]
  have hcard : (0 : ℝ) < Fintype.card (P → ZMod M) := by exact_mod_cast Fintype.card_pos
  have hsum_top : (∑ a : P → ZMod M, top a) * M ≤ Fintype.card (P → ZMod M) * N * P.card := by
    have h := fun p : P => coordinate_top (M := M) N p
    rw [sum_comm, sum_mul]
    calc (∑ p : P, (∑ a : P → ZMod M, if M ≤ (a p).val + N then (1 : ℝ) else 0) * M)
        ≤ ∑ _p : P, (Fintype.card (P → ZMod M) : ℝ) * N := sum_le_sum fun p _ => by
          rw [mul_comm]; exact h p
      _ = _ := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have hmean (n : ℕ) (hn : n ≤ N) :
      (∑ a, ‖Φ n a‖ ^ 2) / Fintype.card (P → ZMod M) ≤ C ^ 2 + 1 := by
    rw [div_le_iff₀ hcard]
    have h1 := sum_le_sum fun a (_ : a ∈ univ) => hpoint n hn a
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h1
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have hMbig : (P.card : ℝ) * N ^ 3 ≤ M := by exact_mod_cast hM.le.trans' (Nat.le_add_right _ _)
    have h2 : (N : ℝ) ^ 2 * (∑ a, top a) ≤ Fintype.card (P → ZMod M) := by
      have h3 : (N : ℝ) ^ 2 * ((∑ a, top a) * M) ≤
          (N : ℝ) ^ 2 * (Fintype.card (P → ZMod M) * N * P.card) :=
        mul_le_mul_of_nonneg_left hsum_top (sq_nonneg _)
      have h4 : (N : ℝ) ^ 2 * (Fintype.card (P → ZMod M) * N * P.card) ≤
          Fintype.card (P → ZMod M) * M := by nlinarith [hcard.le]
      have h5 : (N : ℝ) ^ 2 * (∑ a, top a) * M ≤ Fintype.card (P → ZMod M) * M := by
        nlinarith
      exact le_of_mul_le_mul_right h5 hMpos
    nlinarith
  -- the weights on the characters
  let W : AddChar (P → ZMod M) ℂ → ℝ := fun ψ =>
    ‖dftFun F ψ‖ ^ 2 / (Fintype.card (P → ZMod M) : ℝ) ^ 2
  have hmom (s : Finset ℕ) : (∑ ψ, W ψ * ‖∑ j ∈ s, ψ (-b j)‖ ^ 2) =
      (∑ a, ‖∑ j ∈ s, F (a + b j)‖ ^ 2) / Fintype.card (P → ZMod M) := by
    rw [character_moment F s b]
    simp only [W, div_mul_eq_mul_div, ← sum_div, mul_pow]
    field_simp
  have hpsum (ψ : AddChar (P → ZMod M) ℂ) (n : ℕ) :
      psum (charPhase b ψ) n = ∑ j ∈ Icc 1 n, ψ (-b j) := by
    refine sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
    simp [charPhase_apply, hj0]
  have hW1 : (∑ ψ, W ψ) = 1 := by
    have h := hmom {1}
    have hb1 : b 1 = 0 := by funext p; simp [b]
    simp only [sum_singleton, hb1, neg_zero, AddChar.map_zero_eq_one, norm_one, one_pow, mul_one,
      add_zero, hFn] at h
    rw [h, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self hcard.ne']
  -- transport to `Fin K`
  let e := Fintype.equivFin (AddChar (P → ZMod M) ℂ)
  refine ⟨Fintype.card (AddChar (P → ZMod M) ℂ), fun i => W (e.symm i),
    fun i => charPhase b (e.symm i), fun i => by positivity, ?_, fun i => charPhase_isPhase b hb _,
    fun n hn => ?_⟩
  · rw [Equiv.sum_comp e.symm W, hW1]
  · rw [Equiv.sum_comp e.symm (fun ψ => W ψ * ‖psum (charPhase b ψ) n‖ ^ 2)]
    simp only [hpsum]
    rw [hmom]
    exact hmean n hn

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
