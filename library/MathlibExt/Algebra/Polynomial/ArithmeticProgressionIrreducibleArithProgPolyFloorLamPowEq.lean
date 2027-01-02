/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryRoot
import MathlibExt.Analysis.SpecialFunctions.RpowRationalLowerBound

/-!
# Exact floor at a power of the arithmetic-progression auxiliary root

`arithProgPoly_floor_lam_pow_eq` proves the exact floor for positive natural coefficients
`a`, `d`, degree `m ≥ 2`, and `1 ≤ p ≤ m - 1` satisfying `p * (m - p) * d ^ 2 < 2 * a`,
when the positive real root solves the auxiliary equation.

The single-exponent bound controls the quadratic defect in a fractional-power lower bound.
A cubic comparison gives the upper bound at the weak cutoff; when that cutoff fails,
the integer hypotheses give `d = 1` and `m = 2 * a`, and a sharper rational comparison applies.

## References

* Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive Arithmetic
  Progression*, INTEGERS 26 (2026), Article A92, Proposition 5.
* The private fractional-power estimates are adapted from `rpow_nat_div` and
  `second_order_lower` in
  `MathlibExt/Algebra/Polynomial/ArithmeticProgressionAuxiliaryFloor.lean` at
  https://github.com/facebookresearch/atlas-lean/pull/8083
  (revision `4b0c374bd66cda6a732381bf49635607776f6fbe`).
-/

namespace MetaMathlibExt

private theorem second_order_lower {r u : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hu : 0 ≤ u) :
    1 + r * u - r * (1 - r) * u ^ 2 / 2 ≤ (1 + u) ^ r := by
  let E (x : ℝ) := (1 + x) ^ r - (1 + r * x - r * (1 - r) * x ^ 2 / 2)
  have hE (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt E (r * ((1 + x) ^ (r - 1) - 1 + (1 - r) * x)) x := by
    apply ((((hasDerivAt_id x).const_add 1).rpow_const (p := r)
      (Or.inl (show 1 + x ≠ 0 by positivity))).sub
      (((hasDerivAt_const_mul r).const_add 1).sub
        ((((hasDerivAt_id x).pow 2).const_mul (r * (1 - r))).div_const 2))).congr_deriv
    simp only [id, Nat.cast_ofNat, mul_one]
    ring
  have hmono : MonotoneOn E (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx ↦ (hE x hx).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ici]
    · exact fun x hx ↦ (hE x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x (hx : 0 < x)
      rw [(hE x hx.le).deriv, Real.rpow_def_of_pos (by positivity)]
      refine mul_nonneg hr ?_
      nlinarith only [Real.add_one_le_exp (Real.log (1 + x) * (r - 1)), hr₁,
        Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)]
  exact sub_nonneg.mp (by simpa [E] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu)

/-- The cubic $(1 + u)(x^3 + (1 - t)x^2) - (1 + u + 2t)x - (1 + u + t)$ is positive when
$0 < u$, $0 < t \le 1$, $0 < n$, $0 < q$, $n / q < x$, and its homogenization in $(n, q)$ is
positive, that is, its value at $n / q$ multiplied by $q^3$. -/
private theorem cubic_pos_of_lt {u t n q x : ℝ} (hu : 0 < u) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hn : 0 < n) (hq : 0 < q) (hx : n / q < x)
    (hN : 0 < (1 + u) * (n ^ 3 + (1 - t) * n ^ 2 * q) -
      (1 + (u + 2 * t)) * n * q ^ 2 - (1 + (u + t)) * q ^ 3) :
    0 < (1 + u) * (x ^ 3 + (1 - t) * x ^ 2) - (1 + (u + 2 * t)) * x - (1 + (u + t)) := by
  have hx₀ : 0 < x := (div_pos hn hq).trans hx
  have ht₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hgap : 0 < x * q - n := sub_pos.mpr ((div_lt_iff₀ hq).mp hx)
  refine pos_of_mul_pos_left (b := n * q ^ 3) ?_ (by positivity)
  have h : 0 < (x * q - n) * ((1 + u) * (x * q * n * (x * q + n) + (1 - t) * (x * q) * n * q) +
      (1 + (u + t)) * q ^ 3) := by positivity
  linear_combination h + (x * q) * hN

private theorem cutoff_or_even {m a d : ℕ} (hm : 2 ≤ m) (hd : 0 < d)
    (hbase : (m - 1) * d ^ 2 < 2 * a) :
    (m + 1) * d ≤ 2 * a ∨ (d = 1 ∧ m = 2 * a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain _ | _ | e := d
  · omega
  · norm_num at hbase ⊢
    omega
  rw [show k + 2 - 1 = k + 1 by omega] at hbase
  obtain h | h := Nat.eq_zero_or_pos (k + e)
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    omega
  · exact .inl (by nlinarith [Nat.zero_le (k * e), Nat.zero_le (k * e * e)])

/-- If $a \ge 1$ is a natural number, $x > 0$ is real and $3 < x^{2a}$, then
$(15 + 4 / a) / (15 - 4 / a) < x$. -/
private theorem ratio_lt_of_three_lt_pow {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x)
    (hpow : (3 : ℝ) < x ^ (2 * a)) : (15 + 4 * (1 / (a : ℝ))) / (15 - 4 * (1 / (a : ℝ))) < x := by
  have hhalf : (19 / 11 : ℝ) < x ^ a := by
    rw [mul_comm 2 a, pow_mul] at hpow
    nlinarith only [hpow, pow_pos hx a]
  obtain rfl | ha₂ := ha.eq_or_lt
  · norm_num at hhalf ⊢
    exact hhalf
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha₂
  calc
    _ = (2 + ((a : ℝ) + 1) * (8 / (11 * a))) / (2 + ((a : ℝ) - 1) * (8 / (11 * a))) := by
      have h₀ : 1 / (a : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos ha'
      have h₁ : 0 < (15 : ℝ) - 4 * (1 / a) := by linarith
      have h₂ : 0 < (a : ℝ) - 1 := by linarith
      rw [div_eq_div_iff h₁.ne' (by positivity)]
      field_simp
      ring
    _ < (1 + a * (8 / (11 * (a : ℝ)))) ^ (1 / (a : ℝ)) :=
      one_add_mul_rpow_inv_gt ha₂ (by positivity)
    _ = (19 / 11) ^ (1 / (a : ℝ)) := by congr 1; field_simp; norm_num
    _ < (x ^ a) ^ (1 / (a : ℝ)) := Real.rpow_lt_rpow (by norm_num) hhalf (by positivity)
    _ = x := by rw [one_div, Real.pow_rpow_inv_natCast hx.le (by omega)]

public theorem arithProgPoly_lam_pow_bounds {m a d : ℕ} (hm : 2 ≤ m) (hd : 0 < d)
    (hda : d ≤ a) (hcase : (m + 1) * d ≤ 2 * a ∨ (d = 1 ∧ m = 2 * a))
    (lam : ℝ) (hlam : 0 < lam)
    (hG : (a : ℝ) * lam ^ (m + 2) + ((a : ℝ) - d) * lam ^ (m + 1) -
      ((a : ℝ) + (m + 1) * d) * lam - ((a : ℝ) + m * d) = 0) (p : ℕ) (hp1 : 1 ≤ p)
    (hpm : p ≤ m - 1) :
    (1 + (m : ℝ) * (d / (a : ℝ))) ^ ((p : ℝ) / m) < lam ^ p ∧
      (a : ℝ) * lam ^ p < a + p * d := by
  have ha := hd.trans_le hda
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let t : ℝ := d / a
  have ht : 0 < t := div_pos hd' ha'
  have ht₁ : t ≤ 1 := (div_le_one ha').2 (by exact_mod_cast hda)
  have hat : (a : ℝ) * t = d := by dsimp only [t]; field_simp
  have hroot : 1 + (m : ℝ) * t < lam ^ m := by
    apply lt_of_mul_lt_mul_left ?_ ha'.le
    nlinarith only [arithProgPoly_lam_pow_gt hm hd hda lam hlam hG,
      congrArg ((m : ℝ) * ·) hat]
  have hfrac (k : ℕ) (hk : 0 < k) : (1 + (m : ℝ) * t) ^ ((k : ℝ) / m) < lam ^ k := by
    have h := Real.rpow_lt_rpow (by positivity) hroot (show 0 < (k : ℝ) / m by positivity)
    rwa [← Real.rpow_natCast_mul hlam.le, mul_div_cancel₀ _ (by positivity),
      Real.rpow_natCast] at h
  refine ⟨hfrac p hp1, ?_⟩
  have hrat := (one_add_mul_rpow_inv_gt hm ht).trans (by simpa using hfrac 1 one_pos)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  push_cast at hG hroot hrat
  let u := (n : ℝ) * t
  have hu : 0 < u := mul_pos hn' ht
  have hN : 0 < (1 + u) * (lam ^ 3 + (1 - t) * lam ^ 2) -
      (1 + (u + 2 * t)) * lam - (1 + (u + t)) := by
    rcases hcase with hcut | ⟨rfl, hma⟩
    · have hcut' : u + 2 * t ≤ 2 := by
        have h : ((n : ℝ) + 1 + 1) * d ≤ 2 * a := by exact_mod_cast hcut
        exact le_of_mul_le_mul_left (by linear_combination h + (n + 2) * hat) ha'
      refine cubic_pos_of_lt (n := 2 + (u + 2 * t)) (q := 2 + u) hu ht ht₁ (by positivity)
        (by positivity) (by convert hrat using 2 <;> dsimp only [u] <;> ring) ?_
      have h : 0 ≤ 2 - (u + 2 * t) := sub_nonneg.mpr hcut'
      have h' : 0 < u * t * ((2 + u) * ((2 - (u + 2 * t)) * (2 + (u + 2 * t))) + 4 * t ^ 2) := by
        positivity
      linear_combination h'
    · have hma' : (n : ℝ) + 1 = 2 * a := by exact_mod_cast hma
      have hu' : (n : ℝ) * t = 2 - t := by
        push_cast at hat
        linear_combination t * hma' + 2 * hat
      have hx := ratio_lt_of_three_lt_pow ha hlam (by
        rw [← hma]
        linear_combination hroot - hu')
      have ht' : 1 / (a : ℝ) = t := by simp [t]
      rw [ht'] at hx
      refine cubic_pos_of_lt hu ht ht₁ (by positivity) (by linarith) hx ?_
      rw [show u = 2 - t from hu']
      have h : 0 < t * (1350 - 2025 * t + 1380 * t ^ 2 - 112 * t ^ 3 - 64 * t ^ 4) := by
        refine mul_pos ht ?_
        nlinarith [sq_nonneg (t - 3 / 4), pow_le_one₀ (n := 3) ht.le ht₁,
          pow_le_one₀ (n := 4) ht.le ht₁]
      linear_combination h
  -- Scale by `a`, then factor `lam ^ n` out of the two highest powers.
  have hlast : lam ^ n < 1 + u := by
    have hdiff : 0 < a * ((1 + u - lam ^ n) * (lam ^ 3 + (1 - t) * lam ^ 2)) := by
      linear_combination (a : ℝ) * hN + hG - (lam ^ (n + 2) + (n + 2) * lam + (n + 1)) * hat
    exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_right hdiff ha'.le) (by positivity))
  -- Interpolate between exponents `0` and `n` with weights `1 - r` and `r`.
  let r : ℝ := p / (n : ℝ)
  have hr : 0 < r := div_pos hp' hn'
  have hr₁ : r ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hpm)
  have hrn : (n : ℝ) * r = p := by dsimp only [r]; field_simp
  have hmean : lam ^ p ≤ r * lam ^ n + (1 - r) := by
    simpa only [← Real.rpow_natCast_mul hlam.le, hrn, Real.rpow_natCast,
      Real.one_rpow, mul_one] using
      Real.geom_mean_le_arith_mean2_weighted (p₁ := lam ^ n) (p₂ := 1)
        hr.le (sub_nonneg.mpr hr₁) (by positivity) zero_le_one (by ring)
  have hpow : lam ^ p < 1 + (p : ℝ) * t := calc
    _ ≤ r * lam ^ n + (1 - r) := hmean
    _ < r * (1 + u) + (1 - r) := by gcongr
    _ = _ := by dsimp only [u]; linear_combination t * hrn
  linear_combination (a : ℝ) * hpow + p * hat

/-- **Exact floor at a power of the auxiliary root (single exponent).** Let $m \ge 2$, let $a$,
$d$ be positive integers, and let $p$ be an integer with $1 \le p \le m - 1$ and
$p(m - p)d^2 < 2a$. If $\lambda > 0$ is a real number with
$a \lambda^{m+2} + (a - d) \lambda^{m+1} - (a + (m + 1)d) \lambda - (a + md) = 0$, then
$\lfloor a \lambda^p \rfloor = a + pd - 1$.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Proposition 5
(`integers-2026-A92-prop-5`). -/
public theorem arithProgPoly_floor_lam_pow_eq {m a d : ℕ} (hm : 2 ≤ m) (ha : 0 < a)
    (hd : 0 < d) (p : ℕ) (hp1 : 1 ≤ p) (hpm : p ≤ m - 1) (had : p * (m - p) * d ^ 2 < 2 * a)
    (lam : ℝ) (hlam : 0 < lam)
    (hG : (a : ℝ) * lam ^ (m + 2) + ((a : ℝ) - d) * lam ^ (m + 1) -
      ((a : ℝ) + (m + 1) * d) * lam - ((a : ℝ) + m * d) = 0) :
    ⌊(a : ℝ) * lam ^ p⌋ = (a : ℤ) + p * d - 1 := by
  have hpm₀ : p ≤ m := by omega
  have hprod : m - 1 ≤ p * (m - p) := by
    simpa only [Nat.add_sub_cancel' hpm₀] using
      Nat.add_sub_one_le_mul (show p ≠ 0 by omega) (show m - p ≠ 0 by omega)
  have hbase : (m - 1) * d ^ 2 < 2 * a :=
    (Nat.mul_le_mul_right (d ^ 2) hprod).trans_lt had
  have hcase := cutoff_or_even hm hd hbase
  have hda : d ≤ a := by
    have h := Nat.mul_le_mul_right d (show 2 ≤ m + 1 by omega)
    omega
  obtain ⟨hfrac, hupper⟩ := arithProgPoly_lam_pow_bounds hm hd hda hcase lam hlam hG p hp1 hpm
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpm' : (p : ℝ) < m := by exact_mod_cast (show p < m by omega)
  let t : ℝ := d / a
  have hlower : (a : ℝ) + p * d - 1 < a * lam ^ p := by
    have hquad : (p : ℝ) * ((m : ℝ) - p) * (d : ℝ) ^ 2 < 2 * a := by
      have h : (p : ℝ) * ((m - p : ℕ) : ℝ) * (d : ℝ) ^ 2 < 2 * a := by
        exact_mod_cast had
      simpa only [Nat.cast_sub hpm₀] using h
    have hr : (p : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 hpm'.le
    have h := second_order_lower (show 0 ≤ (p : ℝ) / m by positivity) hr
      (show 0 ≤ (m : ℝ) * t by positivity)
    have h₁ := mul_le_mul_of_nonneg_left h ha'.le
    have h₂ := mul_lt_mul_of_pos_left hfrac ha'
    have hform : (a : ℝ) * (1 + ((p : ℝ) / m) * ((m : ℝ) * t) -
        ((p : ℝ) / m) * (1 - (p : ℝ) / m) * ((m : ℝ) * t) ^ 2 / 2) =
        a + p * d - (p * ((m : ℝ) - p) * (d : ℝ) ^ 2) / (2 * a) := by
      dsimp only [t]
      field_simp
    rw [hform] at h₁
    have := (div_lt_one (by positivity : 0 < 2 * (a : ℝ))).2 hquad
    linarith
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith

end MetaMathlibExt
