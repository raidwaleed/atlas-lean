/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.Blocks
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Defs
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.WeightedExpSum
import MathlibExt.NumberTheory.DivisorCountRpow

/-!
# Large values of a block

For `M ≥ 1`, the square of `block (5/7) M t` is a Dirichlet polynomial supported on `(M², 16 M²)`
whose coefficient at `m` has norm at most `d(m) M^(-10/7)`, `d` the divisor function. Normalised
by the divisor bound and split into four dyadic ranges, the Montgomery–Halász–Huxley estimate
gives, for every `δ > 0`, a constant `C_δ > 0` such that, for `U ≥ 16`, `M ≥ 1`, `16 M² ≤ U` and
`W > 0`, the number of points of a finite `1`-separated subset of `[0, 2U]` where the modulus of
the block is at least `W` is at most `C_δ U^δ (M^(8/7) W^(-4) + U M^(-4/7) W^(-12))`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex
open MetaMathlibExt.ZetaTwelfthMoment (cutoff)
open MathlibExt.NumberTheory.DirichletPolynomial.LargeValues (Separated)

/- The coefficients of the block at real part `5/7`. -/
private def coef (M : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * ↑((cutoff (n / (2 * M)) - cutoff (n / M)) * (n : ℝ) ^ (-(5 / 7 : ℝ)))

private lemma block_eq (M t : ℝ) :
    block (5 / 7) M t = ∑ n ∈ Icc 1 ⌊4 * M⌋₊, coef M n * (n : ℂ) ^ (I * t) := by
  rw [block]
  refine sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [coef, Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
  push_cast
  ring_nf

private lemma coef_eq_zero {M : ℝ} (hM : 0 < M) {n : ℕ} (h : (n : ℝ) ≤ M ∨ 4 * M ≤ n) :
    coef M n = 0 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hw : cutoff (n / (2 * M)) - cutoff (n / M) = 0 := by
    rcases h with h | h
    · rw [ZetaTwelfthMoment.cutoff_one, ZetaTwelfthMoment.cutoff_one, sub_self]
      · rw [abs_of_nonneg (by positivity), div_le_one hM]; exact h
      · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
    · rw [ZetaTwelfthMoment.cutoff_zero, ZetaTwelfthMoment.cutoff_zero, sub_self]
      · rw [abs_of_nonneg (by positivity), le_div_iff₀ hM]; linarith
      · rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]; linarith
  simp [coef, hw]

private lemma norm_coef_le {M : ℝ} (hM : 1 ≤ M) (n : ℕ) : ‖coef M n‖ ≤ M ^ (-(5 / 7 : ℝ)) := by
  have hMpos : 0 < M := by linarith
  by_cases hn : (n : ℝ) ≤ M
  · rw [coef_eq_zero hMpos (Or.inl hn), norm_zero]; positivity
  · push Not at hn
    have hw : |cutoff (n / (2 * M)) - cutoff (n / M)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [cutoff.nonneg (x := (n : ℝ) / (2 * M)),
        cutoff.le_one (x := (n : ℝ) / (2 * M)), cutoff.nonneg (x := (n : ℝ) / M),
        cutoff.le_one (x := (n : ℝ) / M)]
    rw [coef, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-(5 / 7 : ℝ)))]
    calc |cutoff (n / (2 * M)) - cutoff (n / M)| * (n : ℝ) ^ (-(5 / 7 : ℝ))
        ≤ 1 * M ^ (-(5 / 7 : ℝ)) :=
          mul_le_mul hw (Real.rpow_le_rpow_of_nonpos hMpos hn.le (by norm_num)) (by positivity)
            zero_le_one
      _ = M ^ (-(5 / 7 : ℝ)) := one_mul _

/- The coefficients of the square of the sum truncated at `L`; with `L = ⌊4M⌋` they are those
of the square of the block. -/
private def conv (M : ℝ) (L m : ℕ) : ℂ :=
  ∑ p ∈ (Icc 1 L ×ˢ Icc 1 L).filter (fun p => p.1 * p.2 = m), coef M p.1 * coef M p.2

private lemma sq_eq (M t : ℝ) (L : ℕ) :
    (∑ n ∈ Icc 1 L, coef M n * (n : ℂ) ^ (I * t)) ^ 2 =
      ∑ m ∈ Icc 1 (L * L), conv M L m * (m : ℂ) ^ (I * t) := by
  rw [sq, sum_mul_sum, ← sum_product']
  have h1 : ∀ p ∈ Icc 1 L ×ˢ Icc 1 L, coef M p.1 * (p.1 : ℂ) ^ (I * t) *
      (coef M p.2 * (p.2 : ℂ) ^ (I * t)) =
      (coef M p.1 * coef M p.2) * ((p.1 * p.2 : ℕ) : ℂ) ^ (I * t) := by
    intro p _
    push_cast
    rw [Complex.natCast_mul_natCast_cpow]
    ring
  rw [sum_congr rfl h1]
  have hmaps : ∀ p ∈ Icc 1 L ×ˢ Icc 1 L, (fun p : ℕ × ℕ => p.1 * p.2) p ∈ Icc 1 (L * L) := by
    intro p hp
    rw [mem_product, mem_Icc, mem_Icc] at hp
    rw [mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      Nat.mul_le_mul hp.1.2 hp.2.2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun m _ => ?_
  rw [conv, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

private lemma norm_conv_le {M : ℝ} (hM : 1 ≤ M) (L m : ℕ) :
    ‖conv M L m‖ ≤ (m.divisors.card : ℝ) * M ^ (-(10 / 7 : ℝ)) := by
  have hMpos : 0 < M := by linarith
  have hcard : ((Icc 1 L ×ˢ Icc 1 L).filter (fun p : ℕ × ℕ => p.1 * p.2 = m)).card ≤
      m.divisors.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      have hp' := mem_filter.mp hp
      rw [mem_product, mem_Icc, mem_Icc] at hp'
      simp only [Set.mem_setOf_eq, mem_coe, Nat.mem_divisors]
      refine ⟨⟨p.2, hp'.2.symm⟩, ?_⟩
      rw [← hp'.2]; exact Nat.mul_ne_zero (by omega) (by omega)
    · intro p hp q hq hpq
      have hp' := mem_filter.mp hp
      have hq' := mem_filter.mp hq
      have hp1 := hp'.1
      rw [mem_product, mem_Icc, mem_Icc] at hp1
      have h1 : p.1 ≠ 0 := by omega
      have h2 : p.2 = q.2 := by
        have := hp'.2.trans hq'.2.symm
        rw [show q.1 = p.1 from hpq.symm] at this
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h1) this
      exact Prod.ext hpq h2
  have hterm : ∀ p ∈ (Icc 1 L ×ˢ Icc 1 L).filter (fun p : ℕ × ℕ => p.1 * p.2 = m),
      ‖coef M p.1 * coef M p.2‖ ≤ M ^ (-(10 / 7 : ℝ)) := by
    intro p _
    rw [norm_mul]
    have h := mul_le_mul (norm_coef_le hM p.1) (norm_coef_le hM p.2) (norm_nonneg _)
      (by positivity)
    rw [← Real.rpow_add hMpos] at h
    norm_num at h ⊢
    exact h
  calc ‖conv M L m‖ ≤ ∑ p ∈ (Icc 1 L ×ˢ Icc 1 L).filter (fun p : ℕ × ℕ => p.1 * p.2 = m),
        ‖coef M p.1 * coef M p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ (Icc 1 L ×ˢ Icc 1 L).filter (fun p : ℕ × ℕ => p.1 * p.2 = m),
        M ^ (-(10 / 7 : ℝ)) := sum_le_sum hterm
    _ = (((Icc 1 L ×ˢ Icc 1 L).filter (fun p : ℕ × ℕ => p.1 * p.2 = m)).card : ℝ) *
        M ^ (-(10 / 7 : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m.divisors.card : ℝ) * M ^ (-(10 / 7 : ℝ)) := by
        gcongr

private lemma conv_support {M : ℝ} (hM : 1 ≤ M) {L m : ℕ} (h : conv M L m ≠ 0) :
    M ^ 2 < m ∧ (m : ℝ) < 16 * M ^ 2 := by
  have hMpos : 0 < M := by linarith
  obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hp' := (mem_filter.mp hp).2
  have h1 : coef M p.1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : coef M p.2 ≠ 0 := right_ne_zero_of_mul hne
  have hb1 : M < p.1 ∧ (p.1 : ℝ) < 4 * M := by
    by_contra hc
    rw [not_and_or, not_lt, not_lt] at hc
    exact h1 (coef_eq_zero hMpos hc)
  have hb2 : M < p.2 ∧ (p.2 : ℝ) < 4 * M := by
    by_contra hc
    rw [not_and_or, not_lt, not_lt] at hc
    exact h2 (coef_eq_zero hMpos hc)
  have hm : (m : ℝ) = p.1 * p.2 := by rw [← hp']; push_cast; ring
  constructor
  · rw [hm, sq]; exact mul_lt_mul'' hb1.1 hb2.1 hMpos.le hMpos.le
  · rw [hm]; nlinarith

/- Dyadic ranges `[2^i N₀, 2^(i+1) N₀)` tile `[N₀, 2^k N₀)`. -/
private lemma sum_dyadic_Ico (f : ℕ → ℂ) (N₀ : ℕ) (k : ℕ) :
    ∑ i ∈ range k, ∑ m ∈ Ico (2 ^ i * N₀) (2 ^ (i + 1) * N₀), f m =
      ∑ m ∈ Ico N₀ (2 ^ k * N₀), f m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_Ico_consecutive]
    · exact Nat.le_mul_of_pos_left N₀ (Nat.two_pow_pos k)
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))

/- Splitting a polynomial supported on `[N₀, 16 N₀)` into four dyadic pieces. -/
private lemma split_four (b : ℕ → ℂ) {N₀ : ℕ} (s : Finset ℕ)
    (hb : ∀ m, b m ≠ 0 → N₀ ≤ m ∧ m < 16 * N₀) (hs : ∀ m, b m ≠ 0 → m ∈ s) (e : ℕ → ℂ) :
    ∑ m ∈ s, b m * e m = ∑ i ∈ range 4, ∑ m ∈ Icc (2 ^ i * N₀) (2 * (2 ^ i * N₀)),
      (if m < 2 ^ (i + 1) * N₀ then b m else 0) * e m := by
  have h1 : ∑ m ∈ s, b m * e m = ∑ m ∈ s ∪ Ico N₀ (16 * N₀), b m * e m := by
    refine sum_subset subset_union_left fun m hm hm' => ?_
    by_cases h : b m = 0
    · rw [h, zero_mul]
    · exact absurd (hs m h) hm'
  have h2 : ∑ m ∈ Ico N₀ (16 * N₀), b m * e m = ∑ m ∈ s ∪ Ico N₀ (16 * N₀), b m * e m := by
    refine sum_subset subset_union_right fun m hm hm' => ?_
    by_cases h : b m = 0
    · rw [h, zero_mul]
    · exact absurd (mem_Ico.mpr (hb m h)) hm'
  have h3 : ∀ i ∈ range 4, ∑ m ∈ Icc (2 ^ i * N₀) (2 * (2 ^ i * N₀)),
      (if m < 2 ^ (i + 1) * N₀ then b m else 0) * e m =
      ∑ m ∈ Ico (2 ^ i * N₀) (2 ^ (i + 1) * N₀), b m * e m := by
    intro i _
    simp only [ite_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext m
    simp only [mem_filter, mem_Icc, mem_Ico, pow_succ]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, by linarith⟩
  rw [sum_congr rfl h3, sum_dyadic_Ico, h1, ← h2]
  norm_num

/- The two terms of the Huxley bound for a piece, in terms of `M` and `W`. -/
private lemma piece_terms {U M Wl Cd δ' : ℝ} {N : ℕ} (hM : 1 ≤ M) (hW : 0 < Wl) (hCd : 0 < Cd)
    (hδ' : 0 < δ') (hUM : 16 * M ^ 2 ≤ U) (hN : (N : ℝ) ≤ 16 * M ^ 2) :
    (N : ℝ) ^ 2 * (M ^ (10 / 7 : ℝ) / (Cd * (16 * M ^ 2) ^ δ') * Wl ^ 2 / 4) ^ (-2 : ℤ) +
      2 * U * (N : ℝ) ^ 4 * (M ^ (10 / 7 : ℝ) / (Cd * (16 * M ^ 2) ^ δ') * Wl ^ 2 / 4) ^ (-6 : ℤ) ≤
      (4096 * Cd ^ 2 + 2 ^ 29 * Cd ^ 6) * U ^ (6 * δ') *
        (M ^ (8 / 7 : ℝ) / Wl ^ 4 + U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12) := by
  have hMpos : 0 < M := by linarith
  have hUpos : 0 < U := by nlinarith
  set A : ℝ := (16 * M ^ 2) ^ δ' with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow (by nlinarith) hδ'.le
  have hAU : A ≤ U ^ δ' := Real.rpow_le_rpow (by positivity) hUM hδ'.le
  have hA6 : A ^ 6 ≤ U ^ (6 * δ') := by
    rw [show (6 : ℝ) * δ' = δ' * ((6 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hUpos.le,
      Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith) hAU 6
  have hA2 : A ^ 2 ≤ A ^ 6 := pow_le_pow_right₀ hA1 (by norm_num)
  set P : ℝ := M ^ (10 / 7 : ℝ) with hP
  have hPpos : 0 < P := by positivity
  have hY : (P / (Cd * A) * Wl ^ 2 / 4) ^ (-2 : ℤ) = 16 * Cd ^ 2 * A ^ 2 / (P ^ 2 * Wl ^ 4) := by
    rw [zpow_neg, zpow_ofNat]; field_simp; ring
  have hY6 : (P / (Cd * A) * Wl ^ 2 / 4) ^ (-6 : ℤ) =
      4096 * Cd ^ 6 * A ^ 6 / (P ^ 6 * Wl ^ 12) := by
    rw [zpow_neg, zpow_ofNat]; field_simp; ring
  rw [hY, hY6]
  have hM4 : M ^ 4 = M ^ (8 / 7 : ℝ) * P ^ 2 := by
    rw [hP, ← Real.rpow_natCast (M ^ (10 / 7 : ℝ)), ← Real.rpow_mul hMpos.le,
      ← Real.rpow_add hMpos, ← Real.rpow_natCast]
    norm_num
  have hM8 : M ^ 8 = M ^ (-(4 / 7) : ℝ) * P ^ 6 := by
    rw [hP, ← Real.rpow_natCast (M ^ (10 / 7 : ℝ)), ← Real.rpow_mul hMpos.le,
      ← Real.rpow_add hMpos, ← Real.rpow_natCast]
    norm_num
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN2 : (N : ℝ) ^ 2 ≤ 256 * M ^ 4 := by nlinarith
  have hN4 : (N : ℝ) ^ 4 ≤ 65536 * M ^ 8 := by
    have := pow_le_pow_left₀ hN0 hN 4
    nlinarith
  have hW4 : 0 < Wl ^ 4 := by positivity
  have hW12 : 0 < Wl ^ 12 := by positivity
  have hU6 : 0 ≤ U ^ (6 * δ') := by positivity
  have t1 : (N : ℝ) ^ 2 * (16 * Cd ^ 2 * A ^ 2 / (P ^ 2 * Wl ^ 4)) ≤
      4096 * Cd ^ 2 * U ^ (6 * δ') * (M ^ (8 / 7 : ℝ) / Wl ^ 4) := by
    calc (N : ℝ) ^ 2 * (16 * Cd ^ 2 * A ^ 2 / (P ^ 2 * Wl ^ 4))
        ≤ (256 * M ^ 4) * (16 * Cd ^ 2 * A ^ 2 / (P ^ 2 * Wl ^ 4)) :=
          mul_le_mul_of_nonneg_right hN2 (by positivity)
      _ = 4096 * Cd ^ 2 * A ^ 2 * (M ^ (8 / 7 : ℝ) / Wl ^ 4) := by
          rw [hM4]; field_simp; ring
      _ ≤ 4096 * Cd ^ 2 * U ^ (6 * δ') * (M ^ (8 / 7 : ℝ) / Wl ^ 4) := by
          gcongr; exact hA2.trans hA6
  have t2 : 2 * U * (N : ℝ) ^ 4 * (4096 * Cd ^ 6 * A ^ 6 / (P ^ 6 * Wl ^ 12)) ≤
      2 ^ 29 * Cd ^ 6 * U ^ (6 * δ') * (U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12) := by
    calc 2 * U * (N : ℝ) ^ 4 * (4096 * Cd ^ 6 * A ^ 6 / (P ^ 6 * Wl ^ 12))
        ≤ 2 * U * (65536 * M ^ 8) * (4096 * Cd ^ 6 * A ^ 6 / (P ^ 6 * Wl ^ 12)) := by
          gcongr
      _ = 2 ^ 29 * Cd ^ 6 * A ^ 6 * (U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12) := by
          rw [hM8]; field_simp; ring
      _ ≤ 2 ^ 29 * Cd ^ 6 * U ^ (6 * δ') * (U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12) := by
          gcongr
  have hsum : (4096 * Cd ^ 2 + 2 ^ 29 * Cd ^ 6) * U ^ (6 * δ') *
      (M ^ (8 / 7 : ℝ) / Wl ^ 4 + U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12) ≥
      4096 * Cd ^ 2 * U ^ (6 * δ') * (M ^ (8 / 7 : ℝ) / Wl ^ 4) +
        2 ^ 29 * Cd ^ 6 * U ^ (6 * δ') * (U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12) := by
    have h1 : 0 ≤ 4096 * Cd ^ 2 * U ^ (6 * δ') * (U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12) := by
      positivity
    have h2 : 0 ≤ 2 ^ 29 * Cd ^ 6 * U ^ (6 * δ') * (M ^ (8 / 7 : ℝ) / Wl ^ 4) := by positivity
    nlinarith
  linarith

/- Large values count for a block, for `δ > 0`, `U ≥ 16`, `M ≥ 1`, `16 M^2 ≤ U` and `W > 0`:
points of a finite `1`-separated subset of `[0, 2U]` where the modulus of the block is at least
`W`. -/
public theorem card_large_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U M Wl : ℝ}, 16 ≤ U → 1 ≤ M → 16 * M ^ 2 ≤ U → 0 < Wl →
      ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Icc 0 (2 * U)) → Separated S 1 →
        (∀ t ∈ S, Wl ≤ ‖block (5 / 7) M t‖) →
        (S.card : ℝ) ≤ C * U ^ δ * (M ^ (8 / 7 : ℝ) / Wl ^ 4 + U * M ^ (-(4 / 7) : ℝ) / Wl ^
            12) := by
  set δ' : ℝ := δ / 12 with hδ'def
  have hδ' : 0 < δ' := by positivity
  obtain ⟨Cd, hCd, hdiv⟩ := exists_card_divisors_le_mul_rpow hδ'
  obtain ⟨CH, hH⟩ := MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.huxleyBound (δ / 2)
    (by positivity)
  set CH' : ℝ := max CH 0 with hCH'
  refine ⟨4 * CH' * 2 ^ (δ / 2) * (4096 * Cd ^ 2 + 2 ^ 29 * Cd ^ 6) + 1, by positivity, ?_⟩
  intro U M Wl hU hM hUM hW S hS hsep hval
  have hMpos : 0 < M := by linarith
  have hUpos : 0 < U := by linarith
  set L : ℕ := ⌊4 * M⌋₊ with hL
  set N₀ : ℕ := ⌊M ^ 2⌋₊ + 1 with hN₀
  have hN₀M : M ^ 2 < N₀ := by rw [hN₀]; push_cast; exact Nat.lt_floor_add_one _
  have hN₀M' : (N₀ : ℝ) ≤ M ^ 2 + 1 := by
    rw [hN₀]; push_cast; linarith [Nat.floor_le (sq_nonneg M)]
  set A : ℝ := (16 * M ^ 2) ^ δ' with hA
  have hApos : 0 < A := by positivity
  set κ : ℝ := M ^ (10 / 7 : ℝ) / (Cd * A) with hκ
  have hκpos : 0 < κ := by positivity
  set b : ℕ → ℂ := fun m => conv M L m * κ with hb
  have hb1 : ∀ m, ‖b m‖ ≤ 1 := by
    intro m
    by_cases hc : conv M L m = 0
    · simp [hb, hc]
    · have hsupp := conv_support hM hc
      have hm1 : (m : ℝ) ≤ 16 * M ^ 2 := hsupp.2.le
      have hdm : (m.divisors.card : ℝ) ≤ Cd * A := by
        refine (hdiv m).trans (mul_le_mul_of_nonneg_left ?_ hCd.le)
        exact Real.rpow_le_rpow (Nat.cast_nonneg m) hm1 hδ'.le
      rw [hb]; simp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκpos.le]
      have hM10 : M ^ (-(10 / 7 : ℝ)) * M ^ (10 / 7 : ℝ) = 1 := by
        rw [← Real.rpow_add hMpos]; norm_num
      calc ‖conv M L m‖ * κ ≤ ((m.divisors.card : ℝ) * M ^ (-(10 / 7 : ℝ))) * κ :=
            mul_le_mul_of_nonneg_right (norm_conv_le hM L m) hκpos.le
        _ ≤ (Cd * A * M ^ (-(10 / 7 : ℝ))) * κ := by gcongr
        _ = 1 := by
            rw [hκ]; field_simp
            rw [← Real.rpow_add hMpos]; norm_num
  have hbsupp : ∀ m, b m ≠ 0 → N₀ ≤ m ∧ m < 16 * N₀ := by
    intro m hm
    have hc : conv M L m ≠ 0 := by
      intro h; apply hm; simp [hb, h]
    have hsupp := conv_support hM hc
    constructor
    · have : (N₀ : ℝ) ≤ m := by
        have h1 : (⌊M ^ 2⌋₊ : ℝ) < m := (Nat.floor_le (sq_nonneg M)).trans_lt hsupp.1
        have h2 : ⌊M ^ 2⌋₊ < m := by exact_mod_cast h1
        rw [hN₀]; exact_mod_cast h2
      exact_mod_cast this
    · have : (m : ℝ) < 16 * N₀ := by linarith
      exact_mod_cast this
  have hbs : ∀ m, b m ≠ 0 → m ∈ Icc 1 (L * L) := by
    intro m hm
    have hc : conv M L m ≠ 0 := by
      intro h; apply hm; simp [hb, h]
    obtain ⟨p, hp, _⟩ := exists_ne_zero_of_sum_ne_zero hc
    have hp' := mem_filter.mp hp
    have hp1 := hp'.1
    rw [mem_product, mem_Icc, mem_Icc] at hp1
    rw [mem_Icc, ← hp'.2]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      Nat.mul_le_mul hp1.1.2 hp1.2.2⟩
  set Y : ℝ := κ * Wl ^ 2 with hY
  have hYpos : 0 < Y := by positivity
  have hval2 : ∀ t ∈ S, Y ≤ ‖∑ m ∈ Icc 1 (L * L), b m * (m : ℂ) ^ (I * t)‖ := by
    intro t ht
    have he : ∑ m ∈ Icc 1 (L * L), b m * (m : ℂ) ^ (I * t) = (κ : ℂ) * block (5 / 7) M t ^ 2 := by
      rw [block_eq, sq_eq, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp only [hb]; ring
    rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκpos.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le (hval t ht) 2) hκpos.le
  set P : ℕ → ℝ → ℂ := fun i t => ∑ m ∈ Icc (2 ^ i * N₀) (2 * (2 ^ i * N₀)),
    (if m < 2 ^ (i + 1) * N₀ then b m else 0) * (m : ℂ) ^ (I * t) with hP
  have hsplit : ∀ t : ℝ, ∑ m ∈ Icc 1 (L * L), b m * (m : ℂ) ^ (I * t) = ∑ i ∈ range 4, P i t :=
    fun t => split_four b _ hbsupp hbs _
  set Si : ℕ → Finset ℝ := fun i => S.filter (fun t => Y / 4 ≤ ‖P i t‖) with hSi
  have hcover : S ⊆ (range 4).biUnion Si := by
    intro t ht
    by_contra hc
    have hall : ∀ i ∈ range 4, ‖P i t‖ < Y / 4 := by
      intro i hi
      by_contra hc'
      exact hc (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨ht, le_of_not_gt hc'⟩⟩)
    have h1 := hval2 t ht
    rw [hsplit] at h1
    have h2 : ‖∑ i ∈ range 4, P i t‖ < Y := by
      calc ‖∑ i ∈ range 4, P i t‖ ≤ ∑ i ∈ range 4, ‖P i t‖ := norm_sum_le _ _
        _ < ∑ i ∈ range 4, Y / 4 := sum_lt_sum_of_nonempty (by simp) hall
        _ = Y := by simp; ring
    linarith
  have hcard : (S.card : ℝ) ≤ ∑ i ∈ range 4, ((Si i).card : ℝ) := by
    have := (card_le_card hcover).trans card_biUnion_le
    exact_mod_cast this
  have hpiece : ∀ i ∈ range 4, ((Si i).card : ℝ) ≤ CH' * 2 ^ (δ / 2) *
      ((4096 * Cd ^ 2 + 2 ^ 29 * Cd ^ 6) * U ^ δ *
        (M ^ (8 / 7 : ℝ) / Wl ^ 4 + U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12)) := by
    intro i hi
    have hi4 : i < 4 := mem_range.mp hi
    set N : ℕ := 2 ^ i * N₀ with hNdef
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (by omega))
    have hN16 : (N : ℝ) ≤ 16 * M ^ 2 := by
      have h8 : (2 : ℝ) ^ i ≤ 8 := by
        have : 2 ^ i ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      rw [hNdef]; push_cast
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      nlinarith
    have hNT : (N : ℝ) ≤ 2 * U := by linarith
    have hcoef : ∀ m, ‖(if m < 2 ^ (i + 1) * N₀ then b m else 0)‖ ≤ 1 := by
      intro m; split_ifs
      · exact hb1 m
      · simp
    have hS' : ∀ t ∈ Si i, t ∈ Set.Icc 0 (2 * U) := fun t ht => hS t (mem_filter.mp ht).1
    have hsep' : Separated (Si i) 1 := fun s hs t ht hst =>
      hsep s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 hst
    have hval' : ∀ t ∈ Si i, Y / 4 ≤ ‖∑ m ∈ Icc N (2 * N),
        (if m < 2 ^ (i + 1) * N₀ then b m else 0) * (m : ℂ) ^ (I * t)‖ :=
      fun t ht => (mem_filter.mp ht).2
    have h := hH N (fun m => if m < 2 ^ (i + 1) * N₀ then b m else 0) (Y / 4) (2 * U) (Si i)
      hN1 hNT (by positivity) hcoef hS' hsep' hval'
    have hterms := piece_terms (U := U) (Cd := Cd) hM hW hCd hδ' hUM hN16
    have h6 : U ^ (6 * δ') = U ^ (δ / 2) := by rw [hδ'def]; ring_nf
    rw [h6] at hterms
    have hT : (2 * U) ^ (δ / 2) = 2 ^ (δ / 2) * U ^ (δ / 2) := Real.mul_rpow (by norm_num) hUpos.le
    have hUδ : U ^ (δ / 2) * U ^ (δ / 2) = U ^ δ := by rw [← Real.rpow_add hUpos]; ring_nf
    have hYeq : Y / 4 = M ^ (10 / 7 : ℝ) / (Cd * (16 * M ^ 2) ^ δ') * Wl ^ 2 / 4 := by
      rw [hY, hκ, hA]
    rw [hYeq] at h
    have hX0 : 0 ≤ (N : ℝ) ^ 2 * (M ^ (10 / 7 : ℝ) / (Cd * (16 * M ^ 2) ^ δ') * Wl ^ 2 / 4) ^ (-2 :
        ℤ) +
        2 * U * (N : ℝ) ^ 4 * (M ^ (10 / 7 : ℝ) / (Cd * (16 * M ^ 2) ^ δ') * Wl ^ 2 / 4) ^ (-6 :
            ℤ) := by
      positivity
    calc ((Si i).card : ℝ)
        ≤ CH * (2 * U) ^ (δ / 2) * ((N : ℝ) ^ 2 *
            (M ^ (10 / 7 : ℝ) / (Cd * (16 * M ^ 2) ^ δ') * Wl ^ 2 / 4) ^ (-2 : ℤ) +
          2 * U * (N : ℝ) ^ 4 *
            (M ^ (10 / 7 : ℝ) / (Cd * (16 * M ^ 2) ^ δ') * Wl ^ 2 / 4) ^ (-6 : ℤ)) := by
          convert h using 3
      _ ≤ CH' * (2 * U) ^ (δ / 2) * ((N : ℝ) ^ 2 *
            (M ^ (10 / 7 : ℝ) / (Cd * (16 * M ^ 2) ^ δ') * Wl ^ 2 / 4) ^ (-2 : ℤ) +
          2 * U * (N : ℝ) ^ 4 *
            (M ^ (10 / 7 : ℝ) / (Cd * (16 * M ^ 2) ^ δ') * Wl ^ 2 / 4) ^ (-6 : ℤ)) := by
          gcongr; exact le_max_left _ _
      _ ≤ CH' * (2 * U) ^ (δ / 2) * ((4096 * Cd ^ 2 + 2 ^ 29 * Cd ^ 6) * U ^ (δ / 2) *
            (M ^ (8 / 7 : ℝ) / Wl ^ 4 + U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12)) := by
          gcongr
      _ = CH' * 2 ^ (δ / 2) * ((4096 * Cd ^ 2 + 2 ^ 29 * Cd ^ 6) * (U ^ (δ / 2) * U ^ (δ / 2)) *
            (M ^ (8 / 7 : ℝ) / Wl ^ 4 + U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12)) := by
          rw [hT]; ring
      _ = _ := by rw [hUδ]
  have hfinal : 0 ≤ U ^ δ * (M ^ (8 / 7 : ℝ) / Wl ^ 4 + U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12) := by
    positivity
  calc (S.card : ℝ) ≤ ∑ i ∈ range 4, ((Si i).card : ℝ) := hcard
    _ ≤ ∑ i ∈ range 4, CH' * 2 ^ (δ / 2) * ((4096 * Cd ^ 2 + 2 ^ 29 * Cd ^ 6) * U ^ δ *
        (M ^ (8 / 7 : ℝ) / Wl ^ 4 + U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12)) := sum_le_sum hpiece
    _ = (4 * CH' * 2 ^ (δ / 2) * (4096 * Cd ^ 2 + 2 ^ 29 * Cd ^ 6)) * (U ^ δ *
        (M ^ (8 / 7 : ℝ) / Wl ^ 4 + U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (4 * CH' * 2 ^ (δ / 2) * (4096 * Cd ^ 2 + 2 ^ 29 * Cd ^ 6) + 1) * (U ^ δ *
        (M ^ (8 / 7 : ℝ) / Wl ^ 4 + U * M ^ (-(4 / 7) : ℝ) / Wl ^ 12)) := by
        gcongr; linarith
    _ = _ := by ring

/- Trivial bound for a block. -/
public theorem norm_block_le_four_mul {M : ℝ} (hM : 1 ≤ M) (t : ℝ) :
    ‖block (5 / 7) M t‖ ≤ 4 * M := by
  have hMpos : 0 < M := by linarith
  rw [block_eq]
  have h1 : M ^ (-(5 / 7 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  calc ‖∑ n ∈ Icc 1 ⌊4 * M⌋₊, coef M n * (n : ℂ) ^ (I * t)‖
      ≤ ∑ n ∈ Icc 1 ⌊4 * M⌋₊, ‖coef M n * (n : ℂ) ^ (I * t)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 ⌊4 * M⌋₊, (1 : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
        simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_zero, Real.rpow_zero, mul_one]
        exact (norm_coef_le hM n).trans h1
    _ = (⌊4 * M⌋₊ : ℝ) := by simp
    _ ≤ 4 * M := Nat.floor_le (by positivity)

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
