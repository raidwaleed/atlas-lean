/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.CubicPairs
import Mathlib.Order.Interval.Finset.Box

/-!
# Cubics with a square discriminant: the count

The number of integer triples `(a, b, c)` with `|a|, |b|, |c| ≤ H` such that `x³ + a x² + b x + c`
has a nonzero square discriminant and the primes above `3` dividing both `a² - 3b` and
`2a³ - 9ab + 27c` multiply to at most `M ≤ 2 H ^ (1.01)` is `O(H²)`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Eis

/-- The Eisenstein integers of norm between `1` and `M`. -/
private def normBall (M : ℕ) : Finset Eis :=
  ((Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).image fun p ↦ (⟨p.1, p.2⟩ : Eis)).filter
    fun μ ↦ 1 ≤ μ.norm ∧ μ.norm ≤ M

private lemma mem_normBall {μ : Eis} {M : ℕ} : μ ∈ normBall M ↔ 1 ≤ μ.norm ∧ μ.norm ≤ M := by
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(μ.re, μ.im), ?_, rfl⟩, h⟩⟩
  obtain ⟨hx, hy⟩ := abs_le_of_norm_le h.2
  have hM : (1 : ℤ) ≤ M := h.1.trans h.2
  simp only [Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- The sup-norm of the coordinates of an Eisenstein integer. -/
private def ringNum (μ : Eis) : ℕ := max μ.re.natAbs μ.im.natAbs

private lemma ringNum_pos {μ : Eis} (hμ : μ ≠ 0) : 1 ≤ ringNum μ := by
  by_contra h
  unfold ringNum at h
  apply hμ
  ext <;> simp <;> omega

private lemma ringNum_sq_le (μ : Eis) : ((ringNum μ : ℝ)) ^ 2 ≤ 2 * μ.norm := by
  have hn : (μ.norm : ℝ) = (μ.re : ℝ) ^ 2 - μ.re * μ.im + (μ.im : ℝ) ^ 2 := by
    rw [Eis.norm_eq]; push_cast; ring
  rw [ringNum, Nat.cast_max, hn]
  rcases max_choice (μ.re.natAbs : ℝ) μ.im.natAbs with h | h <;>
    rw [h, Nat.cast_natAbs, Int.cast_abs, sq_abs] <;>
    nlinarith [sq_nonneg ((μ.re : ℝ) - μ.im)]

private lemma card_ring (S : Finset Eis) (r : ℕ) (hr : 1 ≤ r) :
    (S.filter fun μ ↦ ringNum μ = r).card ≤ 8 * r := by
  classical
  rw [← Int.card_box (by omega : r ≠ 0)]
  refine Finset.card_le_card_of_injOn (fun μ ↦ (μ.re, μ.im)) (fun μ hμ ↦ ?_) fun μ _ ν _ h ↦ ?_
  · exact Int.mem_box.mpr (Finset.mem_filter.mp hμ).2
  · exact QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Summing over rings. -/
private lemma sum_rings_le (S : Finset Eis) (R : ℕ) (hS : ∀ μ ∈ S, μ ≠ 0 ∧ ringNum μ ≤ R)
    (ψ : ℕ → ℝ) (hψ : ∀ r, 0 ≤ ψ r) (f : Eis → ℝ) (hf : ∀ μ ∈ S, f μ ≤ ψ (ringNum μ)) :
    ∑ μ ∈ S, f μ ≤ ∑ r ∈ Finset.Icc 1 R, 8 * r * ψ r := by
  classical
  have hmaps : ∀ μ ∈ S, ringNum μ ∈ Finset.Icc 1 R := fun μ hμ ↦
    Finset.mem_Icc.mpr ⟨ringNum_pos (hS μ hμ).1, (hS μ hμ).2⟩
  calc ∑ μ ∈ S, f μ ≤ ∑ μ ∈ S, ψ (ringNum μ) := Finset.sum_le_sum hf
    _ = ∑ r ∈ Finset.Icc 1 R, ∑ μ ∈ S.filter (fun μ ↦ ringNum μ = r), ψ (ringNum μ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ r ∈ Finset.Icc 1 R, (S.filter (fun μ ↦ ringNum μ = r)).card * ψ r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_congr rfl (fun μ hμ ↦ by rw [(Finset.mem_filter.mp hμ).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ Finset.Icc 1 R, 8 * r * ψ r := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr1 := (Finset.mem_Icc.mp hr).1
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_ring S r hr1) (hψ r)

private lemma log_le_quarter {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have := Real.log_le_rpow_div (by linarith : 0 ≤ x) (by norm_num : (0 : ℝ) < 1 / 4)
  linarith [show x ^ ((1 : ℝ) / 4) / (1 / 4) = 4 * x ^ ((1 : ℝ) / 4) by ring]

private lemma quarter_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ 3 * y ^ 4) (hy : 0 ≤ y) :
    x ^ ((1 : ℝ) / 4) ≤ 4 / 3 * y := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos hx (by positivity) (by norm_num), Real.rpow_ofNat]
  nlinarith [pow_nonneg hy 4]

private lemma three_add_log_nonneg {H : ℝ} (hH : 0 ≤ H) : 0 ≤ 3 + Real.log (2 * H + 1) := by
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * H + 1 by linarith)]

private lemma bound1_nonneg {H s : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ s) : 0 ≤ bound1 H s := by
  have hl := three_add_log_nonneg hH
  unfold bound1; positivity

/-- The bound on one ring. -/
private noncomputable def ringBound (H : ℝ) (r : ℕ) : ℝ :=
  2 * (H * (3 + Real.log (2 * H + 1)) / r) +
    8 * (H * Real.sqrt H * (3 + Real.log (2 * H + 1)) / r ^ 2) + 8 * (H ^ 2 / r ^ 3) +
    (if (r : ℝ) ^ 2 < 8 * H then 4 * (H * Real.sqrt H / r ^ 2) + Real.sqrt H else 0) + 1

private lemma ringBound_nonneg {H : ℝ} (hH : 1 ≤ H) (r : ℕ) : 0 ≤ ringBound H r := by
  have hl := three_add_log_nonneg (zero_le_one.trans hH)
  unfold ringBound; positivity

/-- If `c ≥ 0`, `x, y > 0` and `y ≤ k x`, then `c / x ≤ k (c / y)`. -/
private lemma div_le_mul_div {c x y k : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (h : y ≤ k * x) : c / x ≤ k * (c / y) := by
  rw [← mul_div_assoc, div_le_div_iff₀ hx hy]
  linarith [mul_le_mul_of_nonneg_left h hc]

private lemma bound1_le_ringBound {H : ℝ} (hH : 1 ≤ H) {μ : Eis} (hμ0 : μ ≠ 0) :
    bound1 H μ.norm ≤ ringBound H (ringNum μ) := by
  set L := Real.log (2 * H + 1)
  have hl : 0 ≤ 3 + L := three_add_log_nonneg (by linarith)
  set n : ℝ := (μ.norm : ℝ)
  set r : ℝ := ((ringNum μ : ℕ) : ℝ)
  have hn1 : 1 ≤ n := one_le_norm hμ0
  have hr2 : r ^ 2 ≤ 2 * n := ringNum_sq_le μ
  have hr1 : 1 ≤ r := Nat.one_le_cast.mpr (ringNum_pos hμ0)
  have hsn : r / 2 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by nlinarith)
  have hssn : 1 ≤ Real.sqrt (Real.sqrt n) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hn1)
  have hr0 : 0 < r := by linarith
  have hn0 : 0 < n := by linarith
  have t1 := div_le_mul_div (k := 2) (by positivity : 0 ≤ H * (3 + L)) (by linarith) hr0
    (by linarith : r ≤ 2 * Real.sqrt n)
  have t2 := div_le_mul_div (k := 8) (by positivity : 0 ≤ H * Real.sqrt H * (3 + L))
    (by positivity) (by positivity)
    (by nlinarith : r ^ 2 ≤ 8 * (n * Real.sqrt (Real.sqrt n)))
  have t3 := div_le_mul_div (k := 8) (sq_nonneg H) (by positivity) (by positivity)
    (by nlinarith : r ^ 3 ≤ 8 * (n * Real.sqrt n))
  have t4 : (if n < 4 * H then H * Real.sqrt H / n + Real.sqrt H else 0) ≤
      (if r ^ 2 < 8 * H then 4 * (H * Real.sqrt H / r ^ 2) + Real.sqrt H else 0) := by
    split_ifs with h1 h2
    · linarith [div_le_mul_div (k := 4) (by positivity : 0 ≤ H * Real.sqrt H) hn0
        (by positivity) (by linarith : r ^ 2 ≤ 4 * n)]
    · exfalso; apply h2; linarith
    · positivity
    · exact le_rfl
  change bound1 H n ≤ _
  unfold bound1 ringBound
  linarith

private lemma ring_term {H : ℝ} (hH : 1 ≤ H) {R r : ℕ} (hr : r ∈ Finset.Icc 1 R) :
    8 * (r : ℝ) * ringBound H r ≤
      16 * H * (3 + Real.log (2 * H + 1)) +
        64 * H * Real.sqrt H * (3 + Real.log (2 * H + 1)) * (1 / r) + 64 * H ^ 2 * (1 / r ^ 2) +
        (32 * H * Real.sqrt H * (1 / r) + 24 * H) + 8 * R := by
  set L := Real.log (2 * H + 1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  have hrR : (r : ℝ) ≤ R := by exact_mod_cast (Finset.mem_Icc.mp hr).2
  have hr0 : (0 : ℝ) < r := by linarith
  set I : ℝ := if (r : ℝ) ^ 2 < 8 * H then 4 * (H * Real.sqrt H / r ^ 2) + Real.sqrt H else 0
  have hψr : 8 * (r : ℝ) * ringBound H r = 16 * H * (3 + L) +
      64 * H * Real.sqrt H * (3 + L) * (1 / r) + 64 * H ^ 2 * (1 / r ^ 2) + 8 * r * I + 8 * r := by
    change 8 * (r : ℝ) * (2 * (H * (3 + L) / r) + 8 * (H * Real.sqrt H * (3 + L) / r ^ 2) +
      8 * (H ^ 2 / r ^ 3) + I + 1) = _
    field_simp; ring
  have hI8 : 8 * (r : ℝ) * I ≤ 32 * H * Real.sqrt H * (1 / r) + 24 * H := by
    by_cases h : (r : ℝ) ^ 2 < 8 * H
    · have hI : I = 4 * (H * Real.sqrt H / r ^ 2) + Real.sqrt H := ite_eq_left h
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ H by linarith)
      have hsq0 := Real.sqrt_nonneg H
      have hr3 : (r : ℝ) ≤ 3 * Real.sqrt H := by nlinarith
      have e : 8 * (r : ℝ) * (4 * (H * Real.sqrt H / r ^ 2) + Real.sqrt H) =
          32 * H * Real.sqrt H * (1 / r) + 8 * r * Real.sqrt H := by field_simp; ring
      rw [hI, e]
      linarith [mul_le_mul_of_nonneg_right hr3 hsq0]
    · have hI : I = 0 := ite_eq_right h
      rw [hI, mul_zero]; positivity
  rw [hψr]; linarith

private theorem sum_bound1 : ∃ K : ℝ, ∀ (H M : ℕ), 1 ≤ H →
    (M : ℝ) ≤ 2 * (H : ℝ) ^ ((101 : ℝ) / 100) →
    ∑ μ ∈ normBall M, bound1 H μ.norm ≤ K * H ^ 2 := by
  refine ⟨20000, fun H M hH hM ↦ ?_⟩
  classical
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set q : ℝ := (H : ℝ) ^ ((1 : ℝ) / 4) with hqdef
  have hq1 : 1 ≤ q := Real.one_le_rpow hH1 (by norm_num)
  have hq4 : q ^ 4 = H := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hsqH : Real.sqrt H = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set R := Nat.sqrt (2 * M)
  have hRle : (R : ℝ) ≤ 2 * q ^ 3 := by
    have h1 : ((R : ℕ) : ℝ) ^ 2 ≤ 2 * M := by
      have := Nat.sqrt_le' (2 * M); exact_mod_cast this
    have h2 : (H : ℝ) ^ ((101 : ℝ) / 100) ≤ q ^ 6 := by
      rw [show q ^ 6 = (H : ℝ) ^ ((3 : ℝ) / 2) by
        rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
    have : (R : ℝ) ^ 2 ≤ (2 * q ^ 3) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).mp this
  have hMle : (M : ℝ) ≤ 2 * H ^ 2 := by
    have : (H : ℝ) ^ ((101 : ℝ) / 100) ≤ (H : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
    rw [Real.rpow_two] at this; linarith
  set L := Real.log (2 * H + 1)
  have hL : 3 + L ≤ 9 * q := by
    have h1 := log_le_quarter (show (1 : ℝ) ≤ 2 * H + 1 by linarith)
    have h2 := quarter_le (show (0 : ℝ) ≤ 2 * H + 1 by linarith)
      (show 2 * (H : ℝ) + 1 ≤ 3 * q ^ 4 by rw [hq4]; linarith) (by linarith)
    linarith
  have hlogR : 2 + Real.log ((R : ℝ) + 1) ≤ 8 * q := by
    have h1 := log_le_quarter (show (1 : ℝ) ≤ R + 1 by
      have := (Nat.cast_nonneg R : (0 : ℝ) ≤ R); linarith)
    have h2 := quarter_le (show (0 : ℝ) ≤ R + 1 by positivity)
      (show (R : ℝ) + 1 ≤ 3 * q ^ 4 by nlinarith) (by linarith)
    linarith
  -- bound each term on rings
  have hS : ∀ μ ∈ normBall M, μ ≠ 0 ∧ ringNum μ ≤ R := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := mem_normBall.mp hμ
    refine ⟨by rintro rfl; simp at h1, Nat.le_sqrt'.mpr ?_⟩
    have h3 : (μ.norm : ℝ) ≤ M := by exact_mod_cast h2
    exact_mod_cast (show (ringNum μ : ℝ) ^ 2 ≤ 2 * M by linarith [ringNum_sq_le μ])
  have hfψ : ∀ μ ∈ normBall M, bound1 H μ.norm ≤ ringBound H (ringNum μ) :=
    fun μ hμ ↦ bound1_le_ringBound hH1 (hS μ hμ).1
  have hl : 0 ≤ 3 + L := three_add_log_nonneg (by linarith)
  have hsum := sum_rings_le (normBall M) R hS (ringBound H) (ringBound_nonneg hH1) _ hfψ
  refine hsum.trans ?_
  -- harmonic sums over `Icc 1 R`
  have hconv : ∀ g : ℝ → ℝ, (∀ x, 1 ≤ x → 0 ≤ g x) →
      ∑ r ∈ Finset.Icc 1 R, g (r : ℝ) ≤ ∑ T ∈ Finset.range (R + 1), g (max (T : ℝ) 1) := by
    intro g hg
    refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans_le (Finset.sum_le_sum_of_subset_of_nonneg
      (fun r hr ↦ ?_) fun T _ _ ↦ hg _ (le_max_right _ _))
    · rw [max_eq_left (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hr).1)]
    · exact Finset.mem_range_succ_iff.mpr (Finset.mem_Icc.mp hr).2
  have hS1 : ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r ≤ 8 * q := by
    have := hconv (fun x ↦ 1 / x) (fun x hx ↦ by positivity)
    exact (this.trans (sum_inv_max_le R)).trans hlogR
  have hS2 : ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r ^ 2 ≤ 3 := by
    have := hconv (fun x ↦ 1 / x ^ 2) (fun x hx ↦ by positivity)
    exact this.trans (sum_inv_sq_max_le R)
  have hR8 := fun r (hr : r ∈ Finset.Icc 1 R) ↦ ring_term hH1 hr
  refine (Finset.sum_le_sum hR8).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum]
  have hRc : ((R + 1 - 1 : ℕ) : ℝ) = R := by simp
  rw [hRc]
  have hsqH0 : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
  have hHq : (H : ℝ) = q ^ 4 := hq4.symm
  rw [hsqH]
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hq0 : 0 ≤ q := by linarith
  have q78 : q ^ 7 ≤ q ^ 8 := pow_le_pow_right₀ hq1 (by norm_num)
  have q68 : q ^ 6 ≤ q ^ 8 := pow_le_pow_right₀ hq1 (by norm_num)
  set S1 := ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r
  set S2 := ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r ^ 2
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun r _ ↦ by positivity
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun r _ ↦ by positivity
  have b1 : (R : ℝ) * (16 * H * (3 + L)) ≤ 288 * H ^ 2 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hRle hL hl (by positivity))
      (show (0 : ℝ) ≤ 16 * H by positivity)
    rw [hHq] at this ⊢; linarith
  have b2 : 64 * H * q ^ 2 * (3 + L) * S1 ≤ 4608 * H ^ 2 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hL hS1 hS10 (by positivity))
      (show 0 ≤ 64 * H * q ^ 2 by positivity)
    rw [hHq] at this ⊢; linarith
  have b3 : 64 * (H : ℝ) ^ 2 * S2 ≤ 192 * H ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS2 (show (0 : ℝ) ≤ 64 * H ^ 2 by positivity)
    linarith
  have b4 : 32 * H * q ^ 2 * S1 ≤ 256 * H ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS1 (show 0 ≤ 32 * H * q ^ 2 by positivity)
    rw [hHq] at this ⊢; linarith
  have b5 : (R : ℝ) * (24 * H) ≤ 48 * H ^ 2 := by
    have := mul_le_mul_of_nonneg_right hRle (show (0 : ℝ) ≤ 24 * H by positivity)
    rw [hHq] at this ⊢; linarith
  have b6 : (R : ℝ) * (8 * R) ≤ 32 * H ^ 2 := by
    have := mul_le_mul hRle hRle hR0 (by positivity)
    rw [hHq]; linarith
  linarith [b1, b2, b3, b4, b5, b6]

/-- Recovering the triple from a unit, an element of `normBall` and a pair. -/
private def recover (x : Eis × Eis × (ℤ × Eis)) : ℤ × ℤ × ℤ :=
  let s : ℤ := x.2.1.norm
  let a := x.2.2.1
  let γ := x.1 * (s : Eis) * x.2.1 * x.2.2.2 ^ 3
  let b := (a ^ 2 - s * x.2.2.2.norm) / 3
  (a, b, (2 * γ.re - γ.im - 2 * a ^ 3 + 9 * a * b) / 27)

/-- `cubicSet H M` has at most as many elements as there are pairs attached to `u N(μ) μ`, summed
over the units `u`, which are the elements of `normBall 1`, and the elements `μ` of `normBall M`. -/
private theorem cubicSet_card_le_pairs (H M : ℕ) :
    ((cubicSet H M).ncard : ℝ) ≤ ∑ u ∈ normBall 1, ∑ μ ∈ normBall M,
      ((pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs).ncard : ℝ) := by
  classical
  set S : Set (Eis × Eis × (ℤ × Eis)) := ⋃ u ∈ normBall 1, ⋃ μ ∈ normBall M,
      (fun q ↦ (u, μ, q)) '' pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs with hS
  have hfin : S.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun u _ ↦
      Set.Finite.biUnion (Finset.finite_toSet _) fun μ hμ ↦ (pairsFor_finite _ _ ?_).image _
    have := (mem_normBall.mp hμ).1; omega
  have hsub : cubicSet H M ⊆ recover '' S := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc, ⟨δ, hδ, hdisc⟩, hrad⟩
    set P := a ^ 2 - 3 * b
    set Q := 2 * a ^ 3 - 9 * a * b + 27 * c
    obtain ⟨u, μ, κ, hu, he, hμle⟩ := gammaOf_decomp hδ hdisc
    have hN := gammaOf_norm hdisc
    have hγ0 : gammaOf Q δ ≠ 0 := by
      intro h0; apply hδ; have := congrArg QuadraticAlgebra.im h0; simp [gammaOf] at this; omega
    have hμ0 : μ ≠ 0 := by rintro rfl; exact hγ0 (by simpa using he)
    have hκ0 : κ ≠ 0 := by rintro rfl; exact hγ0 (by simpa using he)
    have hun : u.norm = 1 := Eis.isUnit_iff_norm.mp hu
    have hμ1 := Eis.norm_pos hμ0
    have hPeq : P = μ.norm * κ.norm := by
      have h1 : P ^ 3 = (μ.norm * κ.norm) ^ 3 := by
        rw [← hN, he, Eis.norm_mul, Eis.norm_mul, Eis.norm_mul, hun, Eis.norm_intCast,
          Eis.norm_pow]; ring
      exact (Odd.strictMono_pow (by decide : Odd 3)).injective h1
    have hQ : 2 * (gammaOf Q δ).re - (gammaOf Q δ).im = Q :=
      gammaOf_trace Q δ (two_dvd_of_disc hdisc)
    have hu_mem : u ∈ normBall 1 := mem_normBall.mpr ⟨hun.ge, hun.le⟩
    have hμ_mem : μ ∈ normBall M :=
      mem_normBall.mpr ⟨hμ1, hμle.trans (by exact_mod_cast hrad)⟩
    have hs : ((μ.norm.natAbs : ℕ) : ℤ) = μ.norm := by
      rw [Int.natCast_natAbs, abs_of_nonneg hμ1.le]
    refine ⟨(u, μ, (a, κ)), Set.mem_biUnion hu_mem (Set.mem_biUnion hμ_mem ⟨(a, κ), ?_, rfl⟩), ?_⟩
    · refine ⟨ha, hκ0, ?_, ?_⟩
      · rw [hs, ← hPeq]; simp only [P]; rw [show a ^ 2 - (a ^ 2 - 3 * b) = 3 * b by ring, abs_mul]
        norm_num; exact_mod_cast hb
      · rw [hs, ← hPeq, show u * (μ.norm : Eis) * μ * κ ^ 3 = gammaOf Q δ from he.symm, hQ]
        rw [show Q + a ^ 3 - 3 * a * P = 27 * c by simp only [Q, P]; ring, abs_mul]
        norm_num; exact_mod_cast hc
    · simp only [recover]
      rw [← hPeq, show u * (μ.norm : Eis) * μ * κ ^ 3 = gammaOf Q δ from he.symm, hQ]
      have hb' : (a ^ 2 - P) / 3 = b := by simp only [P]; omega
      rw [hb']
      have hc' : (Q - 2 * a ^ 3 + 9 * a * b) / 27 = c := by simp only [Q]; omega
      rw [hc']
  calc ((cubicSet H M).ncard : ℝ) ≤ (S.ncard : ℝ) := by
        exact_mod_cast (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)
    _ ≤ ∑ u ∈ normBall 1, ∑ μ ∈ normBall M,
        ((pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs).ncard : ℝ) := by
        have h1 := Finset.set_ncard_biUnion_le (normBall 1) fun u ↦ ⋃ μ ∈ normBall M,
          (fun q ↦ (u, μ, q)) '' pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs
        rw [← hS] at h1
        refine (Nat.cast_le.mpr h1).trans ?_
        push_cast
        refine Finset.sum_le_sum fun u _ ↦ ?_
        refine (Nat.cast_le.mpr (Finset.set_ncard_biUnion_le _ _)).trans ?_
        push_cast
        refine Finset.sum_le_sum fun μ _ ↦ ?_
        rw [Set.ncard_image_of_injective _ (fun q q' h ↦ by simpa using h)]

private lemma normBall_one_card : (normBall 1).card ≤ 9 :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

/-- There is a constant `C` such that `cubicSet H M` has at most `C H ^ 2` elements whenever `H ≥ 1`
and `M ≤ 2 H ^ (101 / 100)`. -/
theorem cubicSet_card : ∃ C : ℝ, ∀ H M : ℕ, 1 ≤ H →
    (M : ℝ) ≤ 2 * (H : ℝ) ^ ((101 : ℝ) / 100) →
    ((cubicSet H M).ncard : ℝ) ≤ C * (H : ℝ) ^ 2 := by
  obtain ⟨K1, hK1⟩ := pairsFor_card
  obtain ⟨K2, hK2⟩ := sum_bound1
  refine ⟨9 * max K1 0 * max K2 0, fun H M hH hM ↦ ?_⟩
  have hH' : (0 : ℝ) ≤ H := by positivity
  refine (cubicSet_card_le_pairs H M).trans ?_
  have step : ∀ u ∈ normBall 1, ∑ μ ∈ normBall M,
      ((pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs).ncard : ℝ) ≤
        max K1 0 * ∑ μ ∈ normBall M, bound1 H μ.norm := by
    intro u hu
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ hμ ↦ ?_
    have h1 := (mem_normBall.mp hμ).1
    have hu1 : u.norm = 1 := le_antisymm (mem_normBall.mp hu).2 (mem_normBall.mp hu).1
    have hs : 1 ≤ μ.norm.natAbs := by omega
    have hnorm : (u * (μ.norm : Eis) * μ).norm = ((μ.norm.natAbs : ℕ) : ℤ) ^ 3 := by
      rw [Eis.norm_mul, Eis.norm_mul, hu1, Eis.norm_intCast,
        Int.natCast_natAbs, abs_of_nonneg (by omega)]
      ring
    have h := hK1 H _ _ hH hs hnorm
    have hb : 0 ≤ bound1 (H : ℝ) ((μ.norm.natAbs : ℕ) : ℝ) := bound1_nonneg hH' (by positivity)
    have hcast : ((μ.norm.natAbs : ℕ) : ℝ) = (μ.norm : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ μ.norm))]
    rw [hcast] at h hb
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
  have hsum := hK2 H M hH hM
  have hS : 0 ≤ ∑ μ ∈ normBall M, bound1 (H : ℝ) μ.norm :=
    Finset.sum_nonneg fun μ hμ ↦ bound1_nonneg hH' (by
      have := (mem_normBall.mp hμ).1; exact_mod_cast (by omega : 0 ≤ μ.norm))
  calc ∑ u ∈ normBall 1, ∑ μ ∈ normBall M,
        ((pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs).ncard : ℝ)
      ≤ ∑ u ∈ normBall 1, max K1 0 * ∑ μ ∈ normBall M, bound1 H μ.norm :=
        Finset.sum_le_sum step
    _ = (normBall 1).card * (max K1 0 * ∑ μ ∈ normBall M, bound1 H μ.norm) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * (max K1 0 * (max K2 0 * H ^ 2)) := by
        apply mul_le_mul (by exact_mod_cast normBall_one_card) _ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (by positivity))) (le_max_right _ _)
    _ = 9 * max K1 0 * max K2 0 * H ^ 2 := by ring

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
