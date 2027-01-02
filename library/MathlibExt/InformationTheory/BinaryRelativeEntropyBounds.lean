/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryRelativeEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathlibExt.InformationTheory.Pinsker

/-!
# Lower bounds and inversions of the binary relative entropy

`binaryRelativeEntropy_lowerBounds_inversions` states four bounds on the binary relative entropy
`kl(q ‖ p)` in nats (`binaryRelativeEntropy q p`): the lower bound `(p - q)² / (2p)` for
`q ≤ p` and `0 < p < 1`, and three bounds on `p` in terms of `q` and `c` that follow from
`kl(q ‖ p) ≤ c`; the hypotheses of each are listed in the docstring of the theorem.

For `0 ≤ q ≤ p < 1` and `0 < p`, the lower bound adds two elementary inequalities:
`q log (q / p) ≥ (q² - p²) / (2p)`, which is `sinh x ≥ x` at `x = log (p / q)` when `q > 0`,
and `(1 - q) log ((1 - q) / (1 - p)) ≥ p - q`, which is `log x ≥ 1 - 1 / x`.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (Cambridge
University Press, 2025) (not read; unverified), for the binary Pinsker inequality used in the
second bound; the proofs of the other bounds are derived here.
-/

@[expose] public section

open scoped ENNReal unitInterval

namespace MathlibExt.InformationTheory

/-- The two-term real expression `q log (q / p) + (1 - q) log ((1 - q) / (1 - p))`. For
`0 ≤ q ≤ 1` and `0 < p < 1` it is the binary relative entropy in nats. -/
private noncomputable def klReal (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

private theorem kl_eq {q p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binaryRelativeEntropy q p = ENNReal.ofReal (klReal q p) := by
  refine binaryRelativeEntropy_eq_ofReal q p (fun h => ?_) (fun h => ?_)
  · exact absurd (congrArg Subtype.val h) hp0.ne'
  · exact absurd (congrArg Subtype.val h) hp1.ne

private theorem kl_le_iff {q p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {c : ℝ}
    (hc : 0 ≤ c) : binaryRelativeEntropy q p ≤ ENNReal.ofReal c ↔ klReal q p ≤ c := by
  rw [kl_eq hp0 hp1, ENNReal.ofReal_le_ofReal_iff hc]

/-- `(t - 1 / t) / 2 ≤ log t` for `0 < t ≤ 1`: this is `x ≤ sinh x` at `x = - log t`. -/
private theorem half_sub_inv_le_log {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (t - t⁻¹) / 2 ≤ Real.log t := by
  have hx : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.le ht1)
  have h := Real.self_le_sinh_iff.mpr hx
  rw [Real.sinh_eq, Real.exp_neg, neg_neg, Real.exp_log ht] at h
  linarith

/-- `q log (q / p) ≥ (q² - p²) / (2p)` for `0 ≤ q ≤ p` and `0 < p`. -/
private theorem first_term {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : 0 < p) :
    (q ^ 2 - p ^ 2) / (2 * p) ≤ q * Real.log (q / p) := by
  rcases hq.eq_or_lt with rfl | hq
  · rw [zero_mul, div_nonpos_iff]
    right
    constructor <;> nlinarith
  have ht : 0 < q / p := div_pos hq hp
  have h := half_sub_inv_le_log ht ((div_le_one hp).mpr hqp)
  have h' := mul_le_mul_of_nonneg_left h hq.le
  rw [inv_div] at h'
  have e : q * ((q / p - p / q) / 2) = (q ^ 2 - p ^ 2) / (2 * p) := by
    field_simp
  linarith

/-- `(1 - q) log ((1 - q) / (1 - p)) ≥ p - q` for `q ≤ p < 1`. -/
private theorem second_term {q p : ℝ} (hqp : q ≤ p) (hp1 : p < 1) :
    p - q ≤ (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  have ha : 0 < 1 - q := by linarith
  have hb : 0 < 1 - p := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  rw [Real.log_div ha.ne' hb.ne']
  have h' := mul_le_mul_of_nonneg_left h ha.le
  have e : (1 - q) * ((1 - p) / (1 - q) - 1) = q - p := by
    field_simp
    ring
  nlinarith

private theorem lower_bound {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp0 : 0 < p) (hp1 : p < 1) :
    (p - q) ^ 2 / (2 * p) ≤ klReal q p := by
  have h₁ := first_term hq hqp hp0
  have h₂ := second_term hqp hp1
  have e : (p - q) ^ 2 / (2 * p) = (q ^ 2 - p ^ 2) / (2 * p) + (p - q) := by
    field_simp
    ring
  unfold klReal
  linarith

/-- **Lower bounds and inversions of the binary relative entropy.** Let `kl(q ‖ p)` be the binary
relative entropy in nats of the success probabilities `q, p ∈ [0, 1]`, and let `c ≥ 0`.

1. If `q ≤ p` and `0 < p < 1`, then `(p - q)² / (2p) ≤ kl(q ‖ p)`.
2. If `0 < p < 1` and `kl(q ‖ p) ≤ c`, then `|p - q| ≤ √(c / 2)`.
3. If `p < 1` and `kl(q ‖ p) ≤ c`, then `p ≤ q + c + √(c² + 2qc)` and `p ≤ q + √(2qc) + 2c`.
4. If `p < 1` and `kl(0 ‖ p) ≤ c`, then `p ≤ 1 - e^{-c}` and `1 - e^{-c} ≤ c`.

Sources: I. O. Tolstikhin and Y. Seldin, *PAC-Bayes-Empirical-Bernstein Inequality*, Advances in
Neural Information Processing Systems (2013) (not read; unverified); T. M. Cover and J. A. Thomas,
*Elements of Information Theory*, 2nd ed., Wiley-Interscience (2006) (not read; unverified);
Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (Cambridge University Press,
2025), Theorem 7.10 (not read; unverified), for the binary Pinsker inequality in item 2. The proofs
of the other items are derived here. -/
theorem binaryRelativeEntropy_lowerBounds_inversions (q p : I) {c : ℝ} (hc : 0 ≤ c) :
    ((q : ℝ) ≤ p → 0 < (p : ℝ) → (p : ℝ) < 1 →
        ENNReal.ofReal (((p : ℝ) - q) ^ 2 / (2 * p)) ≤ binaryRelativeEntropy q p) ∧
      (0 < (p : ℝ) → (p : ℝ) < 1 → binaryRelativeEntropy q p ≤ ENNReal.ofReal c →
        |(p : ℝ) - q| ≤ √(c / 2)) ∧
      ((p : ℝ) < 1 → binaryRelativeEntropy q p ≤ ENNReal.ofReal c →
        (p : ℝ) ≤ q + c + √(c ^ 2 + 2 * q * c) ∧ (p : ℝ) ≤ q + √(2 * q * c) + 2 * c) ∧
      ((p : ℝ) < 1 → binaryRelativeEntropy 0 p ≤ ENNReal.ofReal c →
        (p : ℝ) ≤ 1 - Real.exp (-c) ∧ 1 - Real.exp (-c) ≤ c) := by
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  refine ⟨fun hqp hp hp1 => ?_, fun hp hp1 h => ?_, fun hp1 h => ?_, fun hp1 h => ?_⟩
  · rw [kl_eq hp hp1]
    exact ENNReal.ofReal_le_ofReal (lower_bound hq0 hqp hp hp1)
  · rw [kl_le_iff hp hp1 hc] at h
    have hpin := Pinsker.binary_pinsker_of_mem_Icc hq0 hq1 hp hp1
    have hsq : ((p : ℝ) - q) ^ 2 ≤ c / 2 := by
      unfold klReal at h
      nlinarith [sq_nonneg ((p : ℝ) - q)]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  · have hs : √(c ^ 2 + 2 * q * c) ≤ c + √(2 * q * c) := by
      rw [Real.sqrt_le_left (by positivity)]
      have := Real.sq_sqrt (show 0 ≤ 2 * (q : ℝ) * c by positivity)
      nlinarith [Real.sqrt_nonneg (2 * (q : ℝ) * c)]
    suffices hm : (p : ℝ) ≤ q + c + √(c ^ 2 + 2 * q * c) from ⟨hm, by linarith⟩
    by_cases hqp : (p : ℝ) ≤ q
    · have := Real.sqrt_nonneg (c ^ 2 + 2 * q * c)
      linarith
    push Not at hqp
    have hp : 0 < (p : ℝ) := lt_of_le_of_lt hq0 hqp
    rw [kl_le_iff hp hp1 hc] at h
    have hlb := lower_bound hq0 hqp.le hp hp1
    have hquad : ((p : ℝ) - q) ^ 2 ≤ 2 * p * c := by
      have := le_trans hlb h
      rwa [div_le_iff₀ (by positivity), mul_comm c] at this
    have hroot := Real.sq_sqrt (show 0 ≤ c ^ 2 + 2 * (q : ℝ) * c by positivity)
    nlinarith [Real.sqrt_nonneg (c ^ 2 + 2 * (q : ℝ) * c)]
  · have he : 1 - Real.exp (-c) ≤ c := by
      have := Real.add_one_le_exp (-c)
      linarith
    refine ⟨?_, he⟩
    rcases hp0.eq_or_lt with h0 | hp
    · rw [← h0]
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)]
    rw [kl_le_iff hp hp1 hc] at h
    unfold klReal at h
    simp only [Set.Icc.coe_zero, zero_mul, sub_zero, zero_add, one_mul, one_div] at h
    have hb : 0 < 1 - (p : ℝ) := by linarith
    rw [Real.log_inv] at h
    have hl : -c ≤ Real.log (1 - p) := by linarith
    have := Real.exp_le_exp.mpr hl
    rw [Real.exp_log hb] at this
    linarith

end MathlibExt.InformationTheory
