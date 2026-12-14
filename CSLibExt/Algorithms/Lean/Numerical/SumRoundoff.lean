/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Nearest rounding of binary sums and differences

This module proves `abs_nearest_roundoff_le_min_and_isFloat` (Shewchuk 1997, §2.2, Lemma 1 and
Corollary 2): for $p$-bit binary floating-point numbers $a, b \in \mathbb{R}$ ($p \ge 1$) in the
unbounded-exponent model, any nearest $p$-bit rounding $r$ of $a + b$ (or $a - b$), regardless of
tie-breaking, satisfies
$$|r - (a + b)| \le \min(|a|, |b|) \qquad \text{and} \qquad \mathrm{IsFloat}\,p\,(r - (a + b)).$$

## Proof overview

1. **Magnitude bound**: Since both $a$ and $b$ are $p$-bit floats, nearest-rounding optimality
   gives $|r - (a + b)| \le |a - (a + b)| = |b|$ and $|r - (a + b)| \le |b - (a + b)| = |a|$.
2. **Exact representability**: Assuming $|b| \le |a|$ with $b \ne 0$ and $s = a + b \ne 0$, every
   nonzero $p$-bit float is an integer multiple of $2^{\mathrm{ulpExp}\,p\,x}$
   (`exists_ulpExp_rep`). Hence $s$ is an integer multiple of $2^{e_b}$ where $e_b =
   \mathrm{ulpExp}\,p\,b$. If $e_s = \mathrm{ulpExp}\,p\,s \le e_b$, then $s$ is itself a $p$-bit
   float so $r - s = 0$. Otherwise $e_b < e_s$, and nearest-rounding optimality forces $r$ to be
   an integer multiple of $2^{e_s}$ (hence of $2^{e_b}$), so $r - s = M \cdot 2^{e_b}$ with
   $|M| \cdot 2^{e_b} = |r - s| \le |b| < 2^p \cdot 2^{e_b}$, giving $|M| < 2^p$.
3. **Subtraction**: Follows immediately by applying the addition result to $(a, -b)$.

## References

* J. R. Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric
  Predicates*, report CMU-CS-96-140R (1997), §2.2, Lemma 1 and Corollary 2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloatingPoint

private lemma isFloat_zero (p : ℕ) : IsFloat p (0 : ℝ) :=
  ⟨0, 0, by positivity, by simp⟩

private lemma isFloat_neg {p : ℕ} {x : ℝ} (hx : IsFloat p x) : IsFloat p (-x) := by
  obtain ⟨m, e, hm, rfl⟩ := hx
  refine ⟨-m, e, by simpa [abs_neg] using hm, ?_⟩
  push_cast
  ring

private lemma isFloat_of_mul_zpow {p : ℕ} {x : ℝ} {m e : ℤ}
    (hx : x = m * (2 : ℝ) ^ e) (hbound : |x| < (2 : ℝ) ^ p * 2 ^ e) :
    IsFloat p x := by
  have he : (0 : ℝ) < 2 ^ e := two_zpow_pos e
  have hm_real : |(m : ℝ)| < (2 : ℝ) ^ p := by
    have hmul : |(m : ℝ)| * 2 ^ e < (2 : ℝ) ^ p * 2 ^ e := by
      simpa [hx, abs_mul, abs_of_pos he] using hbound
    exact lt_of_mul_lt_mul_right hmul he.le
  have hm : |m| < 2 ^ p := by exact_mod_cast hm_real
  exact ⟨m, e, hm, hx⟩

private lemma exists_ulpExp_rep {p : ℕ} {x : ℝ} (hx : x ≠ 0) (hf : IsFloat p x) :
    ∃ m : ℤ, |m| < 2 ^ p ∧ x = m * (2 : ℝ) ^ ulpExp p x := by
  obtain ⟨n, d, hn, rfl⟩ := hf
  have hd_pos : (0 : ℝ) < 2 ^ d := two_zpow_pos d
  have hax : 0 < |(n : ℝ) * 2 ^ d| := abs_pos.mpr hx
  have hlt : |(n : ℝ) * 2 ^ d| < (2 : ℝ) ^ (d + (p : ℤ)) := by
    rw [abs_mul, abs_of_pos hd_pos, zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
    have hn' : |(n : ℝ)| < (2 : ℝ) ^ p := by exact_mod_cast hn
    exact mul_lt_mul_of_pos_left hn' hd_pos
  have hlog : Int.log 2 |(n : ℝ) * 2 ^ d| < d + p :=
    (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hax).mp (by simpa using hlt)
  have hle : ulpExp p ((n : ℝ) * 2 ^ d) ≤ d := by
    unfold ulpExp
    omega
  set e := ulpExp p ((n : ℝ) * 2 ^ d)
  set m : ℤ := n * 2 ^ (d - e).toNat
  have heq : (n : ℝ) * 2 ^ d = (m : ℝ) * 2 ^ e := by
    simp only [m]
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
    congr 2
    ring
  have hbound : |(n : ℝ) * 2 ^ d| < (2 : ℝ) ^ p * 2 ^ e := by
    have hL : |(n : ℝ) * 2 ^ d| < (2 : ℝ) ^ (Int.log 2 |(n : ℝ) * 2 ^ d| + 1) := by
      simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |(n : ℝ) * 2 ^ d|
    have hpow : (2 : ℝ) ^ p * 2 ^ e = (2 : ℝ) ^ (Int.log 2 |(n : ℝ) * 2 ^ d| + 1) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      unfold e ulpExp
      ring
    rwa [hpow]
  have he_pos : (0 : ℝ) < 2 ^ e := two_zpow_pos e
  have hm_real : |(m : ℝ)| < (2 : ℝ) ^ p := by
    have hmul : |(m : ℝ)| * 2 ^ e < (2 : ℝ) ^ p * 2 ^ e := by
      simpa [heq, abs_mul, abs_of_pos he_pos] using hbound
    exact lt_of_mul_lt_mul_right hmul he_pos.le
  exact ⟨m, by exact_mod_cast hm_real, heq⟩

private lemma ulpExp_le_of_nearest {p : ℕ} (hp : 1 ≤ p) {s r : ℝ} (hs : s ≠ 0)
    (hr : IsFloat p r) (hnear : ∀ f : ℝ, IsFloat p f → |r - s| ≤ |f - s|) :
    ∃ m : ℤ, r = m * (2 : ℝ) ^ ulpExp p s := by
  obtain ⟨n, d, hn, rfl⟩ := hr
  set e := ulpExp p s with he_def
  by_cases hed : e ≤ d
  · refine ⟨n * 2 ^ (d - e).toNat, ?_⟩
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
    congr 2
    ring
  · exfalso
    push Not at hed
    have he_pos : (0 : ℝ) < 2 ^ e := two_zpow_pos e
    have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    have hr_lt : |(n : ℝ) * 2 ^ d| < (2 : ℝ) ^ (p - 1) * 2 ^ e := by
      rw [abs_mul, abs_of_pos (two_zpow_pos (K := ℝ) d)]
      have hn' : |(n : ℝ)| < (2 : ℝ) ^ p := by exact_mod_cast hn
      have hd_le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (e - 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have he1 : (2 : ℝ) ^ (e - 1) = (1 / 2) * 2 ^ e := by
        rw [zpow_sub₀ two_ne_zero, zpow_one]
        ring
      calc
        |(n : ℝ)| * 2 ^ d ≤ |(n : ℝ)| * 2 ^ (e - 1) :=
          mul_le_mul_of_nonneg_left hd_le (abs_nonneg _)
        _ < (2 : ℝ) ^ p * 2 ^ (e - 1) := mul_lt_mul_of_pos_right hn' (two_zpow_pos _)
        _ = (2 : ℝ) ^ (p - 1) * 2 ^ e := by rw [h2p, he1]; ring
    have hs_ge : (2 : ℝ) ^ (p - 1) * 2 ^ e ≤ |s| := by
      have hsb := (scaled_bounds hp hs).1
      rw [← he_def, abs_div, abs_of_pos he_pos, le_div_iff₀ he_pos] at hsb
      exact hsb
    let k : ℤ := if 0 ≤ s then 2 ^ (p - 1) else -(2 ^ (p - 1))
    have hk_lt : |k| < 2 ^ p := by
      have h2z : (2 : ℤ) ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp]
      have hposz : (0 : ℤ) < 2 ^ (p - 1) := by positivity
      dsimp only [k]
      split_ifs
      · rw [abs_of_pos hposz]; omega
      · rw [abs_neg, abs_of_pos hposz]; omega
    have hf : IsFloat p ((k : ℝ) * 2 ^ e) := ⟨k, e, hk_lt, rfl⟩
    have hdist_f : |(k : ℝ) * 2 ^ e - s| = |s| - (2 : ℝ) ^ (p - 1) * 2 ^ e := by
      dsimp only [k]
      split_ifs with hs0
      · push_cast
        rw [abs_of_nonneg hs0] at hs_ge ⊢
        rw [abs_of_nonpos (by linarith)]
        ring
      · push Not at hs0
        push_cast
        rw [abs_of_neg hs0] at hs_ge ⊢
        rw [abs_of_nonneg (by linarith)]
        ring
    have hdist_r : |s| - |(n : ℝ) * 2 ^ d| ≤ |(n : ℝ) * 2 ^ d - s| := by
      have htri := abs_sub_abs_le_abs_sub s ((n : ℝ) * 2 ^ d)
      rw [abs_sub_comm] at htri
      linarith
    have hopt := hnear ((k : ℝ) * 2 ^ e) hf
    linarith

private lemma abs_nearest_add_roundoff_of_le {p : ℕ} (hp : 1 ≤ p) {a b r : ℝ}
    (ha : IsFloat p a) (hb : IsFloat p b) (hba : |b| ≤ |a|)
    (hr : IsFloat p r) (hnear : ∀ f : ℝ, IsFloat p f → |r - (a + b)| ≤ |f - (a + b)|) :
    |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b)) := by
  have hle_b : |r - (a + b)| ≤ |b| := by
    simpa [sub_add_eq_sub_sub, abs_neg] using hnear a ha
  have hle_a : |r - (a + b)| ≤ |a| := by
    have h := hnear b hb
    have heq : b - (a + b) = -a := by ring
    rwa [heq, abs_neg] at h
  refine ⟨le_min hle_a hle_b, ?_⟩
  by_cases hb0 : b = 0
  · subst hb0
    rw [abs_zero] at hle_b
    have h0 : r - (a + 0) = 0 := abs_nonpos_iff.mp hle_b
    rw [h0]
    exact isFloat_zero p
  by_cases hs0 : a + b = 0
  · have h0 : |r - (a + b)| ≤ 0 := by
      simpa [hs0] using hnear 0 (isFloat_zero p)
    rw [abs_nonpos_iff.mp h0]
    exact isFloat_zero p
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, abs_zero] at hba
    exact hb0 (abs_nonpos_iff.mp hba)
  obtain ⟨ma, _, hma_eq⟩ := exists_ulpExp_rep ha0 ha
  obtain ⟨mb, _, hmb_eq⟩ := exists_ulpExp_rep hb0 hb
  set ea := ulpExp p a
  set eb := ulpExp p b
  set es := ulpExp p (a + b)
  have heb_le_ea : eb ≤ ea := by
    have hlog : Int.log 2 |b| ≤ Int.log 2 |a| :=
      Int.log_mono_right (abs_pos.mpr hb0) hba
    unfold eb ea ulpExp
    omega
  set K : ℤ := ma * 2 ^ (ea - eb).toNat + mb
  have hab_eq : a + b = (K : ℝ) * 2 ^ eb := by
    simp only [K]
    push_cast
    rw [add_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
      Int.toNat_of_nonneg (by omega), show ea - eb + eb = ea by ring, ← hma_eq, ← hmb_eq]
  by_cases hes : es ≤ eb
  · -- `a + b` is itself a `p`-bit float
    have hab_es : a + b = ((K * 2 ^ (eb - es).toNat : ℤ) : ℝ) * 2 ^ es := by
      push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
        Int.toNat_of_nonneg (by omega), show eb - es + es = eb by ring, hab_eq]
    have hab_bound : |a + b| < (2 : ℝ) ^ p * 2 ^ es := by
      have hsb := (scaled_bounds hp hs0).2
      have hes_pos : (0 : ℝ) < 2 ^ es := two_zpow_pos es
      rw [abs_div, abs_of_pos hes_pos, div_lt_iff₀ hes_pos] at hsb
      exact hsb
    have hab_float : IsFloat p (a + b) := isFloat_of_mul_zpow hab_es hab_bound
    have h0 : |r - (a + b)| ≤ 0 := by simpa using hnear (a + b) hab_float
    rw [abs_nonpos_iff.mp h0]
    exact isFloat_zero p
  · -- `eb < es`: `r` is an integer multiple of `2^es`, hence of `2^eb`
    push Not at hes
    obtain ⟨mr, hmr_eq⟩ := ulpExp_le_of_nearest hp hs0 hr hnear
    set M : ℤ := mr * 2 ^ (es - eb).toNat - K
    have herr_eq : r - (a + b) = (M : ℝ) * 2 ^ eb := by
      simp only [M]
      push_cast
      rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
        Int.toNat_of_nonneg (by omega), show es - eb + eb = es by ring, ← hmr_eq, ← hab_eq]
    have hb_bound : |b| < (2 : ℝ) ^ p * 2 ^ eb := by
      have hsb := (scaled_bounds hp hb0).2
      have heb_pos : (0 : ℝ) < 2 ^ eb := two_zpow_pos eb
      rw [abs_div, abs_of_pos heb_pos, div_lt_iff₀ heb_pos] at hsb
      exact hsb
    exact isFloat_of_mul_zpow herr_eq (lt_of_le_of_lt hle_b hb_bound)

private lemma abs_nearest_add_roundoff {p : ℕ} (hp : 1 ≤ p) {a b r : ℝ}
    (ha : IsFloat p a) (hb : IsFloat p b)
    (hr : IsFloat p r) (hnear : ∀ f : ℝ, IsFloat p f → |r - (a + b)| ≤ |f - (a + b)|) :
    |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b)) := by
  rcases le_total |b| |a| with hba | hab
  · exact abs_nearest_add_roundoff_of_le hp ha hb hba hr hnear
  · have hnear' : ∀ f : ℝ, IsFloat p f → |r - (b + a)| ≤ |f - (b + a)| := by
      simpa [add_comm] using hnear
    have h := abs_nearest_add_roundoff_of_le hp hb ha hab hr hnear'
    simpa [add_comm, min_comm] using h

/-- **The roundoff error of a binary sum or difference is small and representable.** For
$p$-bit floats $a,b$, the signed error of any nearest $p$-bit rounding of $a+b$ has magnitude
at most $\min(|a|,|b|)$ and is itself a $p$-bit float. The same holds for $a-b$. Exponents
are unbounded, and either nearest value is allowed in a tie. -/
public theorem abs_nearest_roundoff_le_min_and_isFloat (p : ℕ) (hp : 1 ≤ p)
    (a b : ℝ) (ha : IsFloat p a) (hb : IsFloat p b) :
    (∀ r : ℝ, IsFloat p r →
      (∀ f : ℝ, IsFloat p f → |r - (a + b)| ≤ |f - (a + b)|) →
        |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b))) ∧
    (∀ r : ℝ, IsFloat p r →
      (∀ f : ℝ, IsFloat p f → |r - (a - b)| ≤ |f - (a - b)|) →
        |r - (a - b)| ≤ min |a| |b| ∧ IsFloat p (r - (a - b))) := by
  refine ⟨fun r hr hnear => abs_nearest_add_roundoff hp ha hb hr hnear, fun r hr hnear => ?_⟩
  have hnear' : ∀ f : ℝ, IsFloat p f → |r - (a + -b)| ≤ |f - (a + -b)| := by
    simpa [sub_eq_add_neg] using hnear
  have h := abs_nearest_add_roundoff hp ha (isFloat_neg hb) hr hnear'
  simpa [sub_eq_add_neg, abs_neg] using h

end Cslib.Algorithms.Lean.FloatingPoint
