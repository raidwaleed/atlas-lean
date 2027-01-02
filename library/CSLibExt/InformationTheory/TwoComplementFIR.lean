/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Numerical.FixedPointFIR

/-!
# Two's-complement implementation of the fixed-point FIR filter

Decoding, wrapped arithmetic, rounded products, word steps, word fold and
output error bound for two's-complement words implementing the fixed-point
FIR filter.

Source: ATLAS, "Two's-complement words implement the fixed-point FIR filter";
D. A. Patterson and J. L. Hennessy, *Computer Organization and Design: The
Hardware/Software Interface*, 5th ed., Morgan Kaufmann, 2014, Chapter 3;
A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, 3rd ed.,
Pearson, 2010, Chapter 6.
-/

@[expose] public section

namespace InformationTheory.TwoComplementFIR

open CSLibExt.Algorithms.Numerical.FixedPointFIR
open MathlibExt.Analysis.Numerical

/-- The integer $z$ lies between the signed code bounds `signedMinCode w` and `signedMaxCode w`,
that is $-2^{w-1} \le z \le 2^{w-1} - 1$, with $w - 1$ truncated at $0$. For $1 \le w$ these are
exactly the integers representable as a signed $w$-bit code. At $w = 0$ the same formula gives
$\{-1, 0\}$, of which only $0$ is representable. -/
def signedFits (w : ℕ) (z : ℤ) : Prop :=
  SaturatingRoundHalfUp.signedMinCode w ≤ z ∧
    z ≤ SaturatingRoundHalfUp.signedMaxCode w

/-- Multiply after sign extension to twice the operand width. -/
def wideProduct {w : ℕ} (a b : BitVec w) : BitVec (2 * w) :=
  a.signExtend (2 * w) * b.signExtend (2 * w)

/-- The wide product of `a` and `b` rounded at scale `2 ^ q` in the `2 * w`-bit register: unchanged
when `q = 0`; for `q ≥ 1`, add the `2 * w`-bit word `2 ^ (q - 1)` with wraparound, then shift
arithmetically right by `q`. -/
def roundedProduct {w : ℕ} (q : ℕ) (a b : BitVec w) : BitVec (2 * w) :=
  let p := wideProduct a b
  if q = 0 then p
  else (p + BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).sshiftRight q

/-- The overflow test of one step: the rounded product changes when narrowed to `w` bits, or
adding its `w`-bit narrowing to `acc` is a signed `w`-bit overflow. -/
def stepOverflow {w : ℕ} (q : ℕ) (acc a b : BitVec w) : Bool :=
  let p := roundedProduct q a b
  decide ((p.setWidth w).signExtend (2 * w) ≠ p) ||
    acc.saddOverflow (p.setWidth w)

/-- One word step: add the rounded product, narrowed to `w` bits, to `acc` with wraparound, and
set the flag to `flag || stepOverflow q acc a b`. -/
def wordStep {w : ℕ} (q : ℕ) (acc : BitVec w) (flag : Bool)
    (a b : BitVec w) : BitVec w × Bool :=
  (acc + (roundedProduct q a b).setWidth w,
    flag || stepOverflow q acc a b)

/-- The word fold: start from the zero word with flag `false`, and at step `n` apply `wordStep` at
scale `q` to the taps `h n` and `x n`. -/
def wordFold {w : ℕ} (q : ℕ) (h x : ℕ → BitVec w) : ℕ → BitVec w × Bool
  | 0 => (0, false)
  | n + 1 =>
    let prev := wordFold q h x n
    wordStep q prev.1 prev.2 (h n) (x n)

/-- Extend a finite tap sequence by zero. -/
def extendWords {w m : ℕ} (a : Fin m → BitVec w) (n : ℕ) : BitVec w :=
  if hn : n < m then a ⟨n, hn⟩ else 0

private theorem signedFits_iff_range (w : ℕ) (z : ℤ) :
    signedFits w z ↔ -(2 : ℤ) ^ (w - 1) ≤ z ∧ z < (2 : ℤ) ^ (w - 1) :=
  and_congr_right fun _ => Int.le_sub_one_iff

private theorem saddOverflow_true_iff_fits (w : ℕ) (a b : BitVec w) :
    a.saddOverflow b = true ↔ ¬ signedFits w (a.toInt + b.toInt) := by
  simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, signedFits_iff_range,
    not_and_or, not_le, not_lt]
  exact or_comm

private theorem smulOverflow_true_iff_fits (w : ℕ) (a b : BitVec w) :
    a.smulOverflow b = true ↔ ¬ signedFits w (a.toInt * b.toInt) := by
  simp only [BitVec.smulOverflow, Bool.or_eq_true, decide_eq_true_eq, signedFits_iff_range,
    not_and_or, not_le, not_lt]
  exact or_comm

private theorem toInt_add_of_fits (w : ℕ) (a b : BitVec w)
    (h : signedFits w (a.toInt + b.toInt)) :
    (a + b).toInt = a.toInt + b.toInt :=
  BitVec.toInt_add_of_not_saddOverflow fun hh => (saddOverflow_true_iff_fits w a b).mp hh h

private theorem toInt_mul_of_fits (w : ℕ) (a b : BitVec w)
    (h : signedFits w (a.toInt * b.toInt)) :
    (a * b).toInt = a.toInt * b.toInt :=
  BitVec.toInt_mul_of_not_smulOverflow fun hh => (smulOverflow_true_iff_fits w a b).mp hh h

private theorem add_eq_ofInt_toInt (w : ℕ) (a b : BitVec w) :
    a + b = BitVec.ofInt w (a.toInt + b.toInt) := by
  conv_lhs => rw [← BitVec.ofInt_toInt (x := a), ← BitVec.ofInt_toInt (x := b)]
  rw [← BitVec.ofInt_add]

private theorem mul_eq_ofInt_toInt (w : ℕ) (a b : BitVec w) :
    a * b = BitVec.ofInt w (a.toInt * b.toInt) := by
  conv_lhs => rw [← BitVec.ofInt_toInt (x := a), ← BitVec.ofInt_toInt (x := b)]
  rw [← BitVec.ofInt_mul]

private theorem prod_add_fits_wide (w : ℕ) (hw : 1 ≤ w) (a b : BitVec w) {c : ℤ} (h₀ : 0 ≤ c)
    (hc : c < (2 : ℤ) ^ (w * 2 - 2)) : signedFits (2 * w) (a.toInt * b.toInt + c) := by
  have h₁ := BitVec.toInt_mul_toInt_le (x := a) (y := b)
  have h₂ := BitVec.le_toInt_mul_toInt (x := a) (y := b)
  rw [signedFits_iff_range, show 2 * w - 1 = w * 2 - 2 + 1 by omega, pow_succ]
  omega

private theorem prod_fits_wide (w : ℕ) (hw : 1 ≤ w) (a b : BitVec w) :
    signedFits (2 * w) (a.toInt * b.toInt) := by
  simpa using prod_add_fits_wide w hw a b le_rfl (by positivity)

private theorem wideProduct_toInt (w : ℕ) (hw : 1 ≤ w) (a b : BitVec w) :
    (wideProduct a b).toInt = a.toInt * b.toInt := by
  have hle : w ≤ 2 * w := by omega
  have ha := BitVec.toInt_signExtend_of_le (x := a) hle
  have hb := BitVec.toInt_signExtend_of_le (x := b) hle
  unfold wideProduct
  rw [toInt_mul_of_fits _ _ _ (by rw [ha, hb]; exact prod_fits_wide w hw a b), ha, hb]

private theorem bias_toInt (w q : ℕ) (hq : q < w) :
    (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt = (2 : ℤ) ^ (q - 1) :=
  BitVec.toInt_ofInt_eq_self (by omega) ((neg_nonpos.mpr (by positivity)).trans (by positivity))
    (pow_lt_pow_right₀ (by norm_num) (by omega))

private theorem prod_add_bias_fits (w q : ℕ) (hw : 1 ≤ w) (hq : q < w)
    (hq0 : 0 < q) (a b : BitVec w) :
    signedFits (2 * w) (a.toInt * b.toInt + (2 : ℤ) ^ (q - 1)) :=
  prod_add_fits_wide w hw a b (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))

private theorem wideProduct_add_bias_fits (w q : ℕ) (hw : 1 ≤ w) (hq : q < w) (hq0 : 0 < q)
    (a b : BitVec w) : signedFits (2 * w) ((wideProduct a b).toInt +
      (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt) := by
  rw [wideProduct_toInt w hw a b, bias_toInt w q hq]
  exact prod_add_bias_fits w q hw hq hq0 a b

private theorem wideProduct_add_bias_toInt (w q : ℕ) (hw : 1 ≤ w) (hq : q < w) (hq0 : 0 < q)
    (a b : BitVec w) : (wideProduct a b + BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt =
      a.toInt * b.toInt + (2 : ℤ) ^ (q - 1) := by
  rw [toInt_add_of_fits _ _ _ (wideProduct_add_bias_fits w q hw hq hq0 a b),
    wideProduct_toInt w hw a b, bias_toInt w q hq]

private theorem roundedProduct_toInt (w q : ℕ) (hw : 1 ≤ w) (hq : q < w)
    (a b : BitVec w) :
    (roundedProduct q a b).toInt = roundHalfUpShift q (a.toInt * b.toInt) := by
  unfold roundedProduct roundHalfUpShift
  cases q with
  | zero => simp [wideProduct_toInt w hw a b]
  | succ q =>
    rw [ite_eq_right (Nat.succ_ne_zero q), BitVec.toInt_sshiftRight,
      wideProduct_add_bias_toInt w (q + 1) hw hq (Nat.succ_pos q), Int.shiftRight_eq_div_pow,
      Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, pow_succ, Int.mul_ediv_cancel _ two_ne_zero]

private theorem trunc_preserves_of_fits (w : ℕ) (hw : 1 ≤ w)
    (p : BitVec (2 * w)) (hfits : signedFits w p.toInt) :
    (p.setWidth w).toInt = p.toInt := by
  obtain ⟨h₁, h₂⟩ := (signedFits_iff_range w p.toInt).mp hfits
  have h : ((2 ^ w : ℕ) : ℤ) = 2 ^ (w - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hw, Nat.cast_pow, Nat.cast_ofNat]
  rw [BitVec.toInt_setWidth, ← Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 (show w ≤ 2 * w by omega)),
    ← BitVec.toInt_eq_toNat_bmod]
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)

private theorem roundtrip_eq_iff_fits (w : ℕ) (hw : 1 ≤ w)
    (p : BitVec (2 * w)) :
    ((p.setWidth w).signExtend (2 * w) = p) ↔ signedFits w p.toInt := by
  have hs := BitVec.toInt_signExtend_of_le (x := p.setWidth w) (show w ≤ 2 * w by omega)
  refine ⟨fun h => ?_, fun h =>
    BitVec.eq_of_toInt_eq (hs.trans (trunc_preserves_of_fits w hw p h))⟩
  rw [h] at hs
  exact hs ▸ ⟨BitVec.le_toInt _, BitVec.toInt_le⟩

private theorem stepOverflow_true_iff (w q : ℕ) (hw : 1 ≤ w) (hq : q < w)
    (acc a b : BitVec w) :
    stepOverflow q acc a b = true ↔
      ¬ signedFits w (roundHalfUpShift q (a.toInt * b.toInt)) ∨
        ¬ signedFits w (acc.toInt + roundHalfUpShift q (a.toInt * b.toInt)) := by
  unfold stepOverflow
  simp only [← roundedProduct_toInt w q hw hq a b, Bool.or_eq_true, decide_eq_true_eq,
    saddOverflow_true_iff_fits, ne_eq, roundtrip_eq_iff_fits w hw]
  by_cases h : signedFits w (roundedProduct q a b).toInt
  · rw [trunc_preserves_of_fits w hw _ h]
  · simp [h]

private theorem not_signedFits_iff (w : ℕ) (z : ℤ) :
    ¬ signedFits w z ↔
      z < SaturatingRoundHalfUp.signedMinCode w ∨
        SaturatingRoundHalfUp.signedMaxCode w < z := by
  unfold signedFits
  simp only [not_and_or, not_le]

private theorem wordStep_flag_eq_firStep (w q : ℕ) (hw : 1 ≤ w) (hq : q < w)
    (acc a b : BitVec w) :
    (wordStep q acc false a b).2 =
      (firStep q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) acc.toInt false a.toInt
        b.toInt).2 := by
  rw [Bool.eq_iff_iff]
  simp only [wordStep, Bool.false_or, stepOverflow_true_iff w q hw hq, not_signedFits_iff, firStep,
    Bool.or_eq_true, decide_eq_true_eq]
  exact or_comm

private theorem wordStep_value_eq_firStep_of_no_overflow (w q : ℕ) (hw : 1 ≤ w)
    (hq : q < w) (acc a b : BitVec w)
    (hno : stepOverflow q acc a b = false) :
    (wordStep q acc false a b).1.toInt =
      (firStep q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) acc.toInt false a.toInt
        b.toInt).1 := by
  have h := mt (stepOverflow_true_iff w q hw hq acc a b).mpr (by simp [hno])
  rw [not_or, not_not, not_not, ← roundedProduct_toInt w q hw hq a b] at h
  obtain ⟨hprod, hsum⟩ := h
  have ht := trunc_preserves_of_fits w hw _ hprod
  change (acc + _).toInt = saturate _ _ (acc.toInt + _)
  unfold saturate
  rw [← roundedProduct_toInt w q hw hq a b, min_eq_right hsum.2, max_eq_right hsum.1, ← ht]
  exact toInt_add_of_fits w _ _ (by rw [ht]; exact hsum)

private theorem mod_two_pow_eq_sum_testBit (n w : ℕ) :
    n % 2 ^ w = ∑ i ∈ Finset.range w, if n.testBit i then 2 ^ i else 0 := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ, ← Nat.toNat_testBit]
    cases n.testBit w <;> simp

private theorem fold_correspondence (w q : ℕ) (hw : 1 ≤ w) (hq : q < w)
    (H X : ℕ → BitVec w) (n : ℕ) :
    ((wordFold q H X n).2 =
      (firFold q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
        (fun n => (X n).toInt) n).2) ∧
    (((wordFold q H X n).2 = false) →
      (wordFold q H X n).1.toInt =
        (firFold q (SaturatingRoundHalfUp.signedMinCode w)
          (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
          (fun n => (X n).toInt) n).1) := by
  induction n with
  | zero => simp [wordFold, firFold_zero]
  | succ n ih =>
    obtain ⟨ih_flag, ih_to⟩ := ih
    simp only [wordFold, firFold_succ, ← ih_flag]
    cases hflag : (wordFold q H X n).2 with
    | true => simp [wordStep, firStep]
    | false =>
      rw [← ih_to hflag]
      -- With a clear prefix, the new word flag is exactly the fresh overflow test.
      exact ⟨wordStep_flag_eq_firStep w q hw hq _ _ _,
        wordStep_value_eq_firStep_of_no_overflow w q hw hq _ _ _⟩

set_option linter.unusedVariables false in
/-- For `1 ≤ w` and `q < w`, two's-complement words implement the fixed-point FIR filter at scale
`2⁻q`:
signed decoding is a range bijection, wrapped arithmetic and signed flags refine
integer arithmetic, and sign-extended wide multiplication followed by safe bias
addition and arithmetic shifting implements half-up rounding. The decoded states
agree at every clean prefix, and fresh overflow detects either an out-of-range
rounded product or an out-of-range running sum. With coefficient and input decoding errors at
most half a grid step, a clean output satisfies `fixed_point_fir_error_bound`.

Source: ATLAS, "Two's-complement words implement the fixed-point FIR filter";
D. A. Patterson and J. L. Hennessy, *Computer Organization and Design: The
Hardware/Software Interface*, 5th ed., Morgan Kaufmann, 2014, Chapter 3;
A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, 3rd ed.,
Pearson, 2010, Chapter 6. -/
public theorem twoComplementWordsImplementFIR
    (w q : ℕ) (hw : 1 ≤ w) (hq : q < w) :
    (∀ u : BitVec w,
      u.toInt =
        (if u.getLsbD (w - 1) then -(2 : ℤ) ^ (w - 1) else 0) +
          ∑ i : Fin (w - 1), if u.getLsbD i.val then (2 : ℤ) ^ i.val else 0) ∧
    (Function.Injective (fun u : BitVec w => u.toInt) ∧
      ∀ z : ℤ, ((∃ u : BitVec w, u.toInt = z) ↔ signedFits w z) ∧
        (signedFits w z ↔ -(2 : ℤ) ^ (w - 1) ≤ z ∧ z < (2 : ℤ) ^ (w - 1))) ∧
    (∀ a b : BitVec w,
      (a + b = BitVec.ofInt w (a.toInt + b.toInt)) ∧
      (a * b = BitVec.ofInt w (a.toInt * b.toInt)) ∧
      (signedFits w (a.toInt + b.toInt) → (a + b).toInt = a.toInt + b.toInt) ∧
      (signedFits w (a.toInt * b.toInt) → (a * b).toInt = a.toInt * b.toInt) ∧
      (a.saddOverflow b = true ↔ ¬ signedFits w (a.toInt + b.toInt)) ∧
      (a.smulOverflow b = true ↔ ¬ signedFits w (a.toInt * b.toInt))) ∧
    (∀ a b : BitVec w,
      signedFits (2 * w) (a.toInt * b.toInt) ∧
      (wideProduct a b).toInt = a.toInt * b.toInt ∧
      (q = 0 → roundedProduct q a b = wideProduct a b) ∧
      (0 < q →
        let p := wideProduct a b
        let bias := BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))
        bias.toInt = (2 : ℤ) ^ (q - 1) ∧
        signedFits (2 * w) (a.toInt * b.toInt + (2 : ℤ) ^ (q - 1)) ∧
        p.saddOverflow bias = false ∧
        (p + bias).toInt = a.toInt * b.toInt + (2 : ℤ) ^ (q - 1) ∧
        roundedProduct q a b = (p + bias).sshiftRight q) ∧
      (roundedProduct q a b).toInt = roundHalfUpShift q (a.toInt * b.toInt)) ∧
    (∀ acc a b : BitVec w,
      (stepOverflow q acc a b = true ↔
        ¬ signedFits w (roundHalfUpShift q (a.toInt * b.toInt)) ∨
          ¬ signedFits w (acc.toInt + roundHalfUpShift q (a.toInt * b.toInt))) ∧
      (wordStep q acc false a b).2 =
        (firStep q (SaturatingRoundHalfUp.signedMinCode w)
          (SaturatingRoundHalfUp.signedMaxCode w) acc.toInt false a.toInt b.toInt).2 ∧
      (stepOverflow q acc a b = false →
        (wordStep q acc false a b).1.toInt =
          (firStep q (SaturatingRoundHalfUp.signedMinCode w)
            (SaturatingRoundHalfUp.signedMaxCode w) acc.toInt false a.toInt b.toInt).1)) ∧
    (∀ H X : ℕ → BitVec w,
      let W := wordFold q H X
      let I := firFold q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
        (fun n => (X n).toInt)
      (∀ n : ℕ, (W n).2 = (I n).2) ∧
      (∀ n : ℕ, (W n).2 = false →
        (W n).1.toInt = (I n).1 ∧
        (stepOverflow q (W n).1 (H n) (X n) = true ↔
          ¬ signedFits w (roundHalfUpShift q ((H n).toInt * (X n).toInt)) ∨
            ¬ signedFits w ((I n).1 +
              roundHalfUpShift q ((H n).toInt * (X n).toInt))))) ∧
    (∀ (m : ℕ) (h x : Fin m → ℝ) (hc xc : Fin m → BitVec w),
      let δ : ℝ := 1 / (2 * (2 : ℝ) ^ q)
      let W := wordFold q (extendWords hc) (extendWords xc) m
      let c := firCode q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
        (fun k => (xc k).toInt)
      ∀ (hdh : ∀ k : Fin m, |decode q (hc k).toInt - h k| ≤ δ)
        (hdx : ∀ k : Fin m, |decode q (xc k).toInt - x k| ≤ δ)
        (hno : W.2 = false),
        firOverflow q (SaturatingRoundHalfUp.signedMinCode w)
          (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
          (fun k => (xc k).toInt) = false ∧
        ∃ ŷ : ℝ, ŷ = decode q c ∧
          (W.1.toInt : ℝ) = (2 : ℝ) ^ q * ŷ ∧
          |ŷ - ∑ k : Fin m, h k * x k| ≤
            δ * (∑ k : Fin m, |h k|) + δ * (∑ k : Fin m, |x k|) +
              (m : ℝ) * δ ^ 2 + (m : ℝ) * δ) := by
  refine ⟨?hdecode, ?hrange, ?harith, ?hround, ?hstep, ?hfold, ?houtput⟩
  · intro u
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
    have h := (Nat.mod_eq_of_lt u.isLt).symm.trans (mod_two_pow_eq_sum_testBit u.toNat (v + 1))
    rw [Finset.sum_range_succ] at h
    rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_getLsbD_last, h, Nat.succ_sub_one,
      Fin.sum_univ_eq_sum_range fun i => if u.getLsbD i then (2 : ℤ) ^ i else 0]
    simp only [BitVec.getLsbD]
    by_cases hv : u.toNat.testBit v = true <;> simp [hv, pow_succ]
    ring
  · refine ⟨fun _ _ => BitVec.eq_of_toInt_eq, fun z => ⟨?_, signedFits_iff_range w z⟩⟩
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨BitVec.le_toInt u, BitVec.toInt_le⟩
    · intro hz
      obtain ⟨h₁, h₂⟩ := (signedFits_iff_range w z).mp hz
      exact ⟨BitVec.ofInt w z, BitVec.toInt_ofInt_eq_self hw h₁ h₂⟩
  · intro a b
    exact ⟨add_eq_ofInt_toInt w a b, mul_eq_ofInt_toInt w a b,
      toInt_add_of_fits w a b, toInt_mul_of_fits w a b,
      saddOverflow_true_iff_fits w a b, smulOverflow_true_iff_fits w a b⟩
  · intro a b
    refine ⟨prod_fits_wide w hw a b, wideProduct_toInt w hw a b, ?hq0, ?hqpos,
      roundedProduct_toInt w q hw hq a b⟩
    · intro hq0
      unfold roundedProduct
      simp [hq0]
    · intro hpos
      have hfits := wideProduct_add_bias_fits w q hw hq hpos a b
      refine ⟨bias_toInt w q hq, prod_add_bias_fits w q hw hq hpos a b, ?_,
        wideProduct_add_bias_toInt w q hw hq hpos a b, ?_⟩
      · exact Bool.eq_false_iff.mpr fun hh => (saddOverflow_true_iff_fits _ _ _).mp hh hfits
      · unfold roundedProduct
        simp [hpos.ne']
  · intro acc a b
    exact ⟨stepOverflow_true_iff w q hw hq acc a b, wordStep_flag_eq_firStep w q hw hq acc a b,
      wordStep_value_eq_firStep_of_no_overflow w q hw hq acc a b⟩
  · intro H X
    refine ⟨fun n => (fold_correspondence w q hw hq H X n).1, ?_⟩
    intro n hn
    have h := (fold_correspondence w q hw hq H X n).2 hn
    exact ⟨h, by rw [stepOverflow_true_iff w q hw hq, h]⟩
  · intro m h x hc xc δ W c hdh hdx hno
    obtain ⟨hf, ht⟩ := fold_correspondence w q hw hq (extendWords hc) (extendWords xc) m
    have hext (a : Fin m → BitVec w) : (fun n => (extendWords a n).toInt) =
        fun i => if hlt : i < m then (a ⟨i, hlt⟩).toInt else 0 := by
      funext n
      by_cases hn : n < m <;> simp [extendWords, hn]
    rw [hext, hext] at hf ht
    have hno' : firOverflow q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
        (fun k => (xc k).toInt) = false := hf.symm.trans hno
    refine ⟨hno', _, rfl, ?_, ?_⟩
    · rw [ht hno]
      exact (mul_div_cancel₀ _ (pow_ne_zero q two_ne_zero)).symm
    · have hb := fixed_point_fir_error_bound q w m h x (fun k => (hc k).toInt)
        (fun k => (xc k).toInt) hdx hdh hno'
      rw [mul_assoc (m : ℝ), ← sq] at hb
      exact hb

end InformationTheory.TwoComplementFIR
