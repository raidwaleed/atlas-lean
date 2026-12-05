/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Set.Finite.Basic
public import MathlibExt.NumberTheory.Digits.BasicReverseDivisors
public import MathlibExt.NumberTheory.Digits.ReverseDivisibility
public import MathlibExt.NumberTheory.Digits.ReverseDivisor
public import MathlibExt.NumberTheory.Digits.ReverseDivisorBasicNineNoPStar
public import MathlibExt.NumberTheory.Digits.ReverseDivisorCoprime
public import MathlibExt.NumberTheory.Digits.ReverseDivisorFourDigits
public import MathlibExt.NumberTheory.Digits.ReverseDivisorQuotientFour
public import MathlibExt.NumberTheory.Digits.ReverseDivisorHasPropertyPStarIffDvd
public import MathlibExt.NumberTheory.Digits.ReverseDivisorHasPropertyPStarOfDvd
public import MathlibExt.NumberTheory.Digits.ReverseDivisorExistsDvdReverseDigitsMul
public import MathlibExt.NumberTheory.Digits.ReverseDivisorPalindromeHasPropertyPStar
public import MathlibExt.NumberTheory.Digits.ReverseDivisorInfiniteDvdReverseDigitsMul
public import MathlibExt.NumberTheory.Digits.ReverseDivisorNoPStar
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse divisors: quotients 4 and 9, and block structure of non-basic quotient-9 reverse divisors

This file proves the remaining two results from Mohamed Ayad and Rachid Bouchenna,
"Which Integer Divides the Reverse of Any of Its Multiples?", *INTEGERS* 25 (2025), Article A37:

* `MathlibExt.NumberTheory.Digits.ReverseDivisorWanted.reverseDigits_eq_four_or_nine_mul`
  (Theorem 1): every decimal reverse divisor has quotient `4` or `9`.
* `MathlibExt.NumberTheory.Digits.ReverseDivisorWanted.reverseDivisor_nine_nonbasic_blocks`
  (Lemma 3): every non-basic quotient-`9` reverse divisor begins and ends with the same basic block
  `S_r = 11 * (10^(r + 2) - 1)`, and the decimal reversal of `11 * n` (for `r = 0`) or
  `(10^(r + 1) + 1) * n` (for `r ≥ 1`) has the prescribed leading and trailing blocks.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.Digits.ReverseDivisorWanted

namespace ReverseDivisorComplete

/-! ### Helper lemmas on base-10 digits and reversals -/

private theorem ofDigits_lt_pow (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length :=
  Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hl

private theorem digits_lt_ten (n : ℕ) : ∀ d ∈ Nat.digits 10 n, d < 10 :=
  fun _ hd => Nat.digits_lt_base (by decide) hd

private theorem ofDigits_take_eq_mod (n j : ℕ) :
    Nat.ofDigits 10 ((Nat.digits 10 n).take j) = n % 10 ^ j := by
  have hsplit : Nat.digits 10 n = (Nat.digits 10 n).take j ++ (Nat.digits 10 n).drop j :=
    (List.take_append_drop j (Nat.digits 10 n)).symm
  have hval : n = Nat.ofDigits 10 ((Nat.digits 10 n).take j) +
      10 ^ ((Nat.digits 10 n).take j).length * Nat.ofDigits 10 ((Nat.digits 10 n).drop j) := by
    conv_lhs => rw [← Nat.ofDigits_digits 10 n, hsplit, Nat.ofDigits_append]
  have hlt : Nat.ofDigits 10 ((Nat.digits 10 n).take j) < 10 ^ ((Nat.digits 10 n).take j).length :=
    ofDigits_lt_pow _ (fun d hd => digits_lt_ten n d (List.mem_of_mem_take hd))
  by_cases hj : j ≤ (Nat.digits 10 n).length
  · have hlen : ((Nat.digits 10 n).take j).length = j := by simp [hj]
    rw [hlen] at hval hlt
    conv_rhs => rw [hval]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · have htake : (Nat.digits 10 n).take j = Nat.digits 10 n :=
      List.take_of_length_le (by omega)
    rw [htake, Nat.ofDigits_digits]
    have hlt_n : n < 10 ^ j := calc
      n = Nat.ofDigits 10 (Nat.digits 10 n) := (Nat.ofDigits_digits 10 n).symm
      _ < 10 ^ (Nat.digits 10 n).length := ofDigits_lt_pow _ (digits_lt_ten n)
      _ ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mod_eq_of_lt hlt_n).symm

private theorem ofDigits_drop_eq_div (n j : ℕ) :
    Nat.ofDigits 10 ((Nat.digits 10 n).drop j) = n / 10 ^ j := by
  have hsplit : Nat.digits 10 n = (Nat.digits 10 n).take j ++ (Nat.digits 10 n).drop j :=
    (List.take_append_drop j (Nat.digits 10 n)).symm
  have hval : n = Nat.ofDigits 10 ((Nat.digits 10 n).take j) +
      10 ^ ((Nat.digits 10 n).take j).length * Nat.ofDigits 10 ((Nat.digits 10 n).drop j) := by
    conv_lhs => rw [← Nat.ofDigits_digits 10 n, hsplit, Nat.ofDigits_append]
  by_cases hj : j ≤ (Nat.digits 10 n).length
  · have hlen : ((Nat.digits 10 n).take j).length = j := by simp [hj]
    have hlt : Nat.ofDigits 10 ((Nat.digits 10 n).take j) < 10 ^ j := by
      have h := ofDigits_lt_pow ((Nat.digits 10 n).take j)
        (fun d hd => digits_lt_ten n d (List.mem_of_mem_take hd))
      rwa [hlen] at h
    rw [hlen] at hval
    conv_rhs => rw [hval]
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  · have hdrop : (Nat.digits 10 n).drop j = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, Nat.ofDigits_nil]
    have hlt_n : n < 10 ^ j := calc
      n = Nat.ofDigits 10 (Nat.digits 10 n) := (Nat.ofDigits_digits 10 n).symm
      _ < 10 ^ (Nat.digits 10 n).length := ofDigits_lt_pow _ (digits_lt_ten n)
      _ ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.div_eq_of_lt hlt_n).symm

private theorem reverseDigits_decomp (n j : ℕ) (_hj : j ≤ (Nat.digits 10 n).length) :
    Nat.reverseDigits 10 n =
      Nat.ofDigits 10 ((Nat.digits 10 n).drop j).reverse +
        10 ^ ((Nat.digits 10 n).length - j) *
          Nat.ofDigits 10 ((Nat.digits 10 n).take j).reverse := by
  have hsplit : Nat.digits 10 n = (Nat.digits 10 n).take j ++ (Nat.digits 10 n).drop j :=
    (List.take_append_drop j (Nat.digits 10 n)).symm
  have hrev : (Nat.digits 10 n).reverse =
      ((Nat.digits 10 n).drop j).reverse ++ ((Nat.digits 10 n).take j).reverse := by
    conv_lhs => rw [hsplit, List.reverse_append]
  rw [Nat.reverseDigits, hrev, Nat.ofDigits_append, List.length_reverse, List.length_drop]

/-- Bounds on `n` and `reverseDigits 10 n` from the top `j` digits of `n` and bottom `j` digits
of `n`. -/
private theorem prefix_bounds (n j : ℕ) (hj : j ≤ (Nat.digits 10 n).length) :
    let L := (Nat.digits 10 n).length
    let hi := n / 10 ^ (L - j)
    let lo_rev := Nat.ofDigits 10 ((Nat.digits 10 n).take j).reverse
    hi * 10 ^ (L - j) ≤ n ∧ n < (hi + 1) * 10 ^ (L - j) ∧
      lo_rev * 10 ^ (L - j) ≤ Nat.reverseDigits 10 n ∧
      Nat.reverseDigits 10 n < (lo_rev + 1) * 10 ^ (L - j) := by
  intro L hi lo_rev
  have hpos : 0 < 10 ^ (L - j) := by positivity
  have h1 : hi * 10 ^ (L - j) ≤ n := by
    dsimp [hi]; rw [mul_comm]; exact Nat.mul_div_le n _
  have h2 : n < (hi + 1) * 10 ^ (L - j) := by
    dsimp [hi]
    have := Nat.div_add_mod n (10 ^ (L - j))
    have := Nat.mod_lt n hpos
    nlinarith
  have hdec := reverseDigits_decomp n j hj
  have hlt_rem : Nat.ofDigits 10 ((Nat.digits 10 n).drop j).reverse < 10 ^ (L - j) := by
    have h := ofDigits_lt_pow ((Nat.digits 10 n).drop j).reverse
      (fun d hd => digits_lt_ten n d (List.mem_of_mem_drop (List.mem_reverse.mp hd)))
    simpa [L] using h
  refine ⟨h1, h2, ?_, ?_⟩
  · dsimp only [lo_rev, L] at hdec hlt_rem ⊢
    rw [hdec, mul_comm (10 ^ ((Nat.digits 10 n).length - j))]
    exact Nat.le_add_left _ _
  · dsimp only [lo_rev, L] at hdec hlt_rem ⊢
    rw [hdec, mul_comm (10 ^ ((Nat.digits 10 n).length - j))]
    linarith

/-- If `n` has `L ≥ j` digits, then `reverseDigits 10 n` begins with `ofDigits 10 (take j).reverse`
and ends with `ofDigits 10 (drop (L - j)).reverse` modulo `10 ^ j`. -/
private theorem reverseDigits_begins_and_ends (n j : ℕ) (hj : j ≤ (Nat.digits 10 n).length) :
    (∃ t m : ℕ, m < 10 ^ t ∧
      Nat.reverseDigits 10 n =
        Nat.ofDigits 10 ((Nat.digits 10 n).take j).reverse * 10 ^ t + m) ∧
      Nat.reverseDigits 10 n % 10 ^ j =
        Nat.ofDigits 10 ((Nat.digits 10 n).drop ((Nat.digits 10 n).length - j)).reverse := by
  constructor
  · refine ⟨(Nat.digits 10 n).length - j, Nat.ofDigits 10 ((Nat.digits 10 n).drop j).reverse,
      ?_, ?_⟩
    · have h := ofDigits_lt_pow ((Nat.digits 10 n).drop j).reverse
        (fun d hd => digits_lt_ten n d (List.mem_of_mem_drop (List.mem_reverse.mp hd)))
      simpa using h
    · rw [reverseDigits_decomp n j hj]; ring
  · have hdec := reverseDigits_decomp n ((Nat.digits 10 n).length - j) (Nat.sub_le _ _)
    have hsub : (Nat.digits 10 n).length - ((Nat.digits 10 n).length - j) = j := by omega
    rw [hsub] at hdec
    have hlt : Nat.ofDigits 10 ((Nat.digits 10 n).drop ((Nat.digits 10 n).length - j)).reverse <
        10 ^ j := by
      have h := ofDigits_lt_pow ((Nat.digits 10 n).drop ((Nat.digits 10 n).length - j)).reverse
        (fun d hd => digits_lt_ten n d (List.mem_of_mem_drop (List.mem_reverse.mp hd)))
      have hlen : ((Nat.digits 10 n).drop ((Nat.digits 10 n).length - j)).reverse.length = j := by
        simp; omega
      rwa [hlen] at h
    rw [hdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Two lists of base-10 digits of the same length `j` with the same `ofDigits 10` value are
equal. -/
private theorem list_eq_of_ofDigits_eq :
    ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
      (∀ d ∈ l₁, d < 10) → (∀ d ∈ l₂, d < 10) →
      Nat.ofDigits 10 l₁ = Nat.ofDigits 10 l₂ → l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | a :: t₁, b :: t₂, hlen, h1, h2, hval => by
    simp only [Nat.ofDigits_cons] at hval
    have ha : a < 10 := h1 a List.mem_cons_self
    have hb : b < 10 := h2 b List.mem_cons_self
    have hab : a = b := by omega
    subst hab
    have ht : Nat.ofDigits 10 t₁ = Nat.ofDigits 10 t₂ := by omega
    congr 1
    exact list_eq_of_ofDigits_eq t₁ t₂ (by simpa using hlen)
      (fun d hd => h1 d (List.mem_cons_of_mem a hd))
      (fun d hd => h2 d (List.mem_cons_of_mem a hd)) ht

private theorem digits_length_of_bounds {x k : ℕ} (hlo : 10 ^ k ≤ x) (hhi : x < 10 ^ (k + 1)) :
    (Nat.digits 10 x).length = k + 1 := by
  have hx : x ≠ 0 := by
    have : 0 < 10 ^ k := by positivity
    omega
  have h1 := Nat.base_pow_length_digits_le 10 x (by decide) hx
  have h2 := Nat.lt_base_pow_length_digits (b := 10) (by decide) (m := x)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : 10 ^ (Nat.digits 10 x).length ≤ 10 ^ k :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have : 10 ^ (k + 2) ≤ 10 ^ (Nat.digits 10 x).length :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have : 10 ^ (k + 1) ≤ x := by
      have hpow : 10 ^ (k + 2) = 10 * 10 ^ (k + 1) := by rw [pow_succ, mul_comm]
      omega
    omega

/-- If `p * 10^s ≤ x < (p + 1) * 10^s` and `10^(j - 1) ≤ p < 10^j` (`1 ≤ j`), then
`reverseDigits 10 x % 10^j = reverseDigits 10 p`. -/
private theorem reverseDigits_mod_of_prefix {x p s j : ℕ} (hj1 : 1 ≤ j)
    (hp_lo : 10 ^ (j - 1) ≤ p) (hp_hi : p < 10 ^ j)
    (hx_lo : p * 10 ^ s ≤ x) (hx_hi : x < (p + 1) * 10 ^ s) :
    Nat.reverseDigits 10 x % 10 ^ j = Nat.reverseDigits 10 p := by
  have hlen_p : (Nat.digits 10 p).length = j := by
    have h := digits_length_of_bounds (x := p) (k := j - 1) hp_lo (by rwa [Nat.sub_add_cancel hj1])
    omega
  have hx_lo' : 10 ^ (s + j - 1) ≤ x := calc
    10 ^ (s + j - 1) = 10 ^ (j - 1) * 10 ^ s := by
      rw [← pow_add]; congr 1; omega
    _ ≤ p * 10 ^ s := Nat.mul_le_mul_right _ hp_lo
    _ ≤ x := hx_lo
  have hx_hi' : x < 10 ^ (s + j) := calc
    x < (p + 1) * 10 ^ s := hx_hi
    _ ≤ 10 ^ j * 10 ^ s := Nat.mul_le_mul_right _ (by omega)
    _ = 10 ^ (s + j) := by rw [← pow_add, add_comm]
  have hlen_x : (Nat.digits 10 x).length = s + j := by
    have h := digits_length_of_bounds (x := x) (k := s + j - 1) hx_lo'
      (by rwa [Nat.sub_add_cancel (by omega)])
    omega
  have hdiv : x / 10 ^ s = p := by
    have hpos : 0 < 10 ^ s := by positivity
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr hx_hi)
    · exact (Nat.le_div_iff_mul_le hpos).mpr hx_lo
  have hdrop : (Nat.digits 10 x).drop s = Nat.digits 10 p := by
    apply list_eq_of_ofDigits_eq
    · simp [hlen_x, hlen_p]
    · intro d hd; exact digits_lt_ten x d (List.mem_of_mem_drop hd)
    · exact digits_lt_ten p
    · rw [ofDigits_drop_eq_div, hdiv, Nat.ofDigits_digits]
  have hbe := (reverseDigits_begins_and_ends x j (by omega)).2
  rw [hlen_x, show s + j - j = s by omega, hdrop] at hbe
  exact hbe

/-! ### Part 1: Every reverse divisor has quotient 4 or 9 -/

private theorem quotient_four_or_nine_decide :
    ∀ k a d : Fin 10, 2 ≤ k.val → 1 ≤ a.val →
      k.val * a.val ≤ d.val → d.val < k.val * (a.val + 1) →
      (k.val * d.val) % 10 = a.val → k.val = 4 ∨ k.val = 9 := by
  decide

/-! ### Part 2: Non-basic quotient-9 reverse divisor block structure -/

private theorem nine_first_digits_decide :
    ∀ a d : Fin 10, 1 ≤ a.val →
      9 * a.val ≤ d.val → d.val < 9 * (a.val + 1) →
      (9 * d.val) % 10 = a.val → a.val = 1 ∧ d.val = 9 := by
  decide

private theorem nine_second_digits_decide :
    ∀ a d : Fin 10,
      9 * (10 + a.val) ≤ 90 + d.val → 90 + d.val < 9 * (10 + a.val + 1) →
      (9 * (10 * d.val + 9)) % 100 = 10 * a.val + 1 → a.val = 0 ∧ d.val = 8 := by
  decide

private theorem nine_run_step_decide :
    ∀ a d : Fin 10,
      d.val + 71 < 9 * a.val → 9 * a.val ≤ d.val + 80 →
      (9 * d.val + 8) % 10 = a.val → (a.val = 9 ∧ d.val = 9) ∨ (a.val = 8 ∧ d.val = 0) := by
  decide

private theorem nine_after_eight_decide :
    ∀ a e : Fin 10,
      e.val + 71 < 9 * a.val → 9 * a.val ≤ e.val + 80 →
      (9 * e.val) % 10 = a.val → a.val = 9 ∧ e.val = 1 := by
  decide

private theorem ofDigits_replicate_nine_eq (r : ℕ) :
    Nat.ofDigits 10 (List.replicate r 9) = 10 ^ r - 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
    have : 1 ≤ 10 ^ r := Nat.one_le_pow r 10 (by decide)
    omega

private theorem ofDigits_nine_block_lo (j : ℕ) :
    Nat.ofDigits 10 ([9, 8] ++ List.replicate j 9) = 10 ^ (j + 2) - 11 := by
  rw [Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_singleton,
    ofDigits_replicate_nine_eq]
  have h1 : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by decide)
  have h2 : 10 ^ (j + 2) = 100 * 10 ^ j := by rw [pow_add]; ring
  simp only [List.length_cons, List.length_nil]
  omega

private theorem ofDigits_nine_block_hi (j : ℕ) :
    Nat.ofDigits 10 (List.replicate j 9 ++ [0, 1]) = 10 ^ (j + 1) + 10 ^ j - 1 := by
  rw [Nat.ofDigits_append, ofDigits_replicate_nine_eq, List.length_replicate,
    Nat.ofDigits_cons, Nat.ofDigits_singleton]
  have h1 : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by decide)
  have h2 : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ]; ring
  omega

private theorem ofDigits_replicate_zero :
    ∀ k : ℕ, Nat.ofDigits 10 (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, Nat.ofDigits_cons, ofDigits_replicate_zero k]

private theorem ofDigits_nine_block_lo_rev (j : ℕ) :
    Nat.ofDigits 10 (([9, 8] ++ List.replicate j 9).reverse) =
      10 ^ (j + 2) - 10 ^ j - 1 := by
  rw [List.reverse_append, List.reverse_replicate, Nat.ofDigits_append,
    ofDigits_replicate_nine_eq, List.length_replicate]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Nat.ofDigits_cons, Nat.ofDigits_nil]
  have h1 : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by decide)
  have h2 : 10 ^ (j + 2) = 100 * 10 ^ j := by rw [pow_add]; ring
  omega

private theorem ofDigits_nine_block_hi_rev (j : ℕ) :
    Nat.ofDigits 10 ((List.replicate j 9 ++ [0, 1]).reverse) = 10 ^ (j + 2) - 99 := by
  rw [List.reverse_append, List.reverse_replicate, Nat.ofDigits_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil,
    ofDigits_replicate_nine_eq]
  have h1 : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by decide)
  have h2 : 10 ^ (j + 2) = 100 * 10 ^ j := by rw [pow_add]; ring
  omega

/-- Inductive step: if a quotient-9 reverse divisor `n` begins with `1 0 9^j` and ends with
`9^j 8 9`, and `j + 3 ≤ L`, then the next pair `(a, d)` of digits is either `(9, 9)` or `(8, 0)`.
-/
private theorem nine_next_pair {n j : ℕ} (h9 : Nat.reverseDigits 10 n = 9 * n)
    (hj3 : j + 3 ≤ (Nat.digits 10 n).length)
    (hlo : n % 10 ^ (j + 2) = 10 ^ (j + 2) - 11)
    (hhi : n / 10 ^ ((Nat.digits 10 n).length - (j + 2)) = 10 ^ (j + 1) + 10 ^ j - 1) :
    let L := (Nat.digits 10 n).length
    let a := (n / 10 ^ (L - (j + 3))) % 10
    let d := (n / 10 ^ (j + 2)) % 10
    (a = 9 ∧ d = 9) ∨ (a = 8 ∧ d = 0) := by
  intro L a d
  have h10j : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by decide)
  have ha_lt : a < 10 := Nat.mod_lt _ (by decide)
  have hd_lt : d < 10 := Nat.mod_lt _ (by decide)
  -- Express `n % 10^(j+3)` and `n / 10^(L - (j+3))`.
  have hn_mod3 : n % 10 ^ (j + 3) = d * 10 ^ (j + 2) + (10 ^ (j + 2) - 11) := by
    have hpow : 10 ^ (j + 3) = 10 ^ (j + 2) * 10 := by rw [pow_succ]
    have hdm := Nat.div_add_mod (n % 10 ^ (j + 3)) (10 ^ (j + 2))
    rw [hpow, Nat.mod_mul_right_mod, hlo] at hdm
    have hdiv : n % (10 ^ (j + 2) * 10) / 10 ^ (j + 2) = d := by
      rw [Nat.mod_mul_right_div_self]
    rw [hpow]; rw [hdiv] at hdm; linarith
  have hn_div3 : n / 10 ^ (L - (j + 3)) = 10 * (10 ^ (j + 1) + 10 ^ j - 1) + a := by
    have hpow : 10 ^ (L - (j + 2)) = 10 ^ (L - (j + 3)) * 10 := by
      rw [← pow_succ]; congr 1; omega
    have h := Nat.div_add_mod (n / 10 ^ (L - (j + 3))) 10
    rw [Nat.div_div_eq_div_mul, ← hpow, hhi] at h
    dsimp only [a]; linarith
  -- Compute `(Nat.digits 10 n).take (j + 3)` and its reverse!
  have htake2 : (Nat.digits 10 n).take (j + 2) = [9, 8] ++ List.replicate j 9 := by
    apply list_eq_of_ofDigits_eq
    · simp; omega
    · intro x hx; exact digits_lt_ten n x (List.mem_of_mem_take hx)
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl) | hx
      · decide
      · decide
      · rw [List.eq_of_mem_replicate hx]; decide
    · rw [ofDigits_take_eq_mod, hlo, ofDigits_nine_block_lo]
  have htake3 : (Nat.digits 10 n).take (j + 3) = [9, 8] ++ List.replicate j 9 ++ [d] := by
    apply list_eq_of_ofDigits_eq
    · simp; omega
    · intro x hx; exact digits_lt_ten n x (List.mem_of_mem_take hx)
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((rfl | rfl) | hx) | rfl
      · decide
      · decide
      · rw [List.eq_of_mem_replicate hx]; decide
      · exact hd_lt
    · rw [ofDigits_take_eq_mod, hn_mod3, Nat.ofDigits_append, ofDigits_nine_block_lo,
        Nat.ofDigits_singleton]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      ring
  have hlo3_rev : Nat.ofDigits 10 ((Nat.digits 10 n).take (j + 3)).reverse =
      10 * (10 ^ (j + 2) - 10 ^ j - 1) + d := by
    rw [htake3, List.reverse_append, List.reverse_singleton, List.singleton_append,
      Nat.ofDigits_cons, ofDigits_nine_block_lo_rev]
    ring
  -- Similarly compute `reverseDigits 10 n % 10 ^ (j + 3)` from `drop (L - (j + 3))`!
  have hdrop3 : (Nat.digits 10 n).drop (L - (j + 3)) =
      a :: (List.replicate j 9 ++ [0, 1]) := by
    apply list_eq_of_ofDigits_eq
    · simp [L]; omega
    · intro x hx; exact digits_lt_ten n x (List.mem_of_mem_drop hx)
    · intro x hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl | rfl
      · exact ha_lt
      · rw [List.eq_of_mem_replicate hx]; decide
      · decide
      · decide
    · rw [ofDigits_drop_eq_div, hn_div3, Nat.ofDigits_cons, ofDigits_nine_block_hi]
      ring
  have hrev_mod3 : Nat.reverseDigits 10 n % 10 ^ (j + 3) =
      a * 10 ^ (j + 2) + (10 ^ (j + 2) - 99) := by
    rw [(reverseDigits_begins_and_ends n (j + 3) hj3).2, hdrop3, List.reverse_cons,
      Nat.ofDigits_append, ofDigits_nine_block_hi_rev, Nat.ofDigits_singleton]
    simp only [List.length_reverse, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    ring
  -- High-end inequalities from `prefix_bounds n (j + 3)`.
  have hpb := prefix_bounds n (j + 3) hj3
  rw [h9] at hpb
  have hpos_pow : 0 < 10 ^ (L - (j + 3)) := by positivity
  have hhi_le : 9 * (n / 10 ^ (L - (j + 3))) ≤
      Nat.ofDigits 10 ((Nat.digits 10 n).take (j + 3)).reverse := by
    have h1 : 9 * (n / 10 ^ (L - (j + 3))) * 10 ^ (L - (j + 3)) <
        (Nat.ofDigits 10 ((Nat.digits 10 n).take (j + 3)).reverse + 1) * 10 ^ (L - (j + 3)) := by
      have := hpb.1; have := hpb.2.2.2; linarith
    have h2 := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hhi_gt : Nat.ofDigits 10 ((Nat.digits 10 n).take (j + 3)).reverse <
      9 * (n / 10 ^ (L - (j + 3)) + 1) := by
    have h1 : Nat.ofDigits 10 ((Nat.digits 10 n).take (j + 3)).reverse * 10 ^ (L - (j + 3)) <
        9 * (n / 10 ^ (L - (j + 3)) + 1) * 10 ^ (L - (j + 3)) := by
      have := hpb.2.1; have := hpb.2.2.1; linarith
    exact Nat.lt_of_mul_lt_mul_right h1
  rw [hn_div3, hlo3_rev] at hhi_le hhi_gt
  have hpow1 : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ]; ring
  have hpow2 : 10 ^ (j + 2) = 100 * 10 ^ j := by rw [pow_add]; ring
  have hbound1 : d + 71 < 9 * a := by omega
  have hbound2 : 9 * a ≤ d + 80 := by omega
  -- Low-end congruence `(9 * d + 8) % 10 = a` from `9 * n % 10^(j+3) = rev(n) % 10^(j+3)`.
  have hcong : (9 * d + 8) % 10 = a := by
    have hmod_eq : (9 * (n % 10 ^ (j + 3))) % 10 ^ (j + 3) =
        Nat.reverseDigits 10 n % 10 ^ (j + 3) := by
      rw [h9, Nat.mul_mod_mod]
    rw [hn_mod3, hrev_mod3] at hmod_eq
    have h100 : 100 ≤ 10 ^ (j + 2) := by
      calc (100 : ℕ) = 10 ^ 2 := by decide
        _ ≤ 10 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlhs : 9 * (d * 10 ^ (j + 2) + (10 ^ (j + 2) - 11)) =
        (9 * d + 8) * 10 ^ (j + 2) + (10 ^ (j + 2) - 99) := by
      zify [show 11 ≤ 10 ^ (j + 2) by omega, show 99 ≤ 10 ^ (j + 2) by omega]; ring
    rw [hlhs] at hmod_eq
    have hdiv := congrArg (· / 10 ^ (j + 2)) hmod_eq
    have hrem_lt : 10 ^ (j + 2) - 99 < 10 ^ (j + 2) := by omega
    have hpow3 : 10 ^ (j + 3) = 10 ^ (j + 2) * 10 := by rw [pow_succ]
    have hrhs_lt : a * 10 ^ (j + 2) + (10 ^ (j + 2) - 99) < 10 ^ (j + 2) * 10 := by nlinarith
    rw [hpow3] at hdiv
    have hstep1 : ((9 * d + 8) * 10 ^ (j + 2) + (10 ^ (j + 2) - 99)) %
        (10 ^ (j + 2) * 10) / 10 ^ (j + 2) = (9 * d + 8) % 10 := by
      rw [Nat.mod_mul_right_div_self, mul_comm (9 * d + 8),
        Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt, add_zero]
    have hstep2 : (a * 10 ^ (j + 2) + (10 ^ (j + 2) - 99)) / 10 ^ (j + 2) = a := by
      rw [mul_comm a, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt, add_zero]
    rw [hstep1, hstep2] at hdiv
    exact hdiv
  exact nine_run_step_decide ⟨a, ha_lt⟩ ⟨d, hd_lt⟩ hbound1 hbound2 hcong

/-- After seeing `(8, 0)` at position `r + 2`, the next pair at `r + 3` must be `(9, 1)`. -/
private theorem nine_after_eight_pair {n r : ℕ} (h9 : Nat.reverseDigits 10 n = 9 * n)
    (hr4 : r + 4 ≤ (Nat.digits 10 n).length)
    (hlo : n % 10 ^ (r + 3) = 10 ^ (r + 2) - 11)
    (hhi : n / 10 ^ ((Nat.digits 10 n).length - (r + 3)) =
      10 * (10 ^ (r + 1) + 10 ^ r - 1) + 8) :
    let L := (Nat.digits 10 n).length
    let a := (n / 10 ^ (L - (r + 4))) % 10
    let e := (n / 10 ^ (r + 3)) % 10
    a = 9 ∧ e = 1 := by
  intro L a e
  have h10r : 1 ≤ 10 ^ r := Nat.one_le_pow r 10 (by decide)
  have ha_lt : a < 10 := Nat.mod_lt _ (by decide)
  have he_lt : e < 10 := Nat.mod_lt _ (by decide)
  have hn_mod4 : n % 10 ^ (r + 4) = e * 10 ^ (r + 3) + (10 ^ (r + 2) - 11) := by
    have hpow : 10 ^ (r + 4) = 10 ^ (r + 3) * 10 := by rw [pow_succ]
    have hdm := Nat.div_add_mod (n % 10 ^ (r + 4)) (10 ^ (r + 3))
    rw [hpow, Nat.mod_mul_right_mod, hlo] at hdm
    have hdiv : n % (10 ^ (r + 3) * 10) / 10 ^ (r + 3) = e := by
      rw [Nat.mod_mul_right_div_self]
    rw [hpow]; rw [hdiv] at hdm; linarith
  have hn_div4 : n / 10 ^ (L - (r + 4)) =
      10 * (10 * (10 ^ (r + 1) + 10 ^ r - 1) + 8) + a := by
    have hpow : 10 ^ (L - (r + 3)) = 10 ^ (L - (r + 4)) * 10 := by
      rw [← pow_succ]; congr 1; omega
    have h := Nat.div_add_mod (n / 10 ^ (L - (r + 4))) 10
    rw [Nat.div_div_eq_div_mul, ← hpow, hhi] at h
    dsimp only [a]; linarith
  have htake4 : (Nat.digits 10 n).take (r + 4) = [9, 8] ++ List.replicate r 9 ++ [0, e] := by
    apply list_eq_of_ofDigits_eq
    · simp; omega
    · intro x hx; exact digits_lt_ten n x (List.mem_of_mem_take hx)
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((rfl | rfl) | hx) | rfl | rfl
      · decide
      · decide
      · rw [List.eq_of_mem_replicate hx]; decide
      · decide
      · exact he_lt
    · rw [ofDigits_take_eq_mod, hn_mod4, Nat.ofDigits_append, ofDigits_nine_block_lo,
        Nat.ofDigits_cons, Nat.ofDigits_singleton]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      rw [pow_succ]
      ring
  have hlo4_rev : Nat.ofDigits 10 ((Nat.digits 10 n).take (r + 4)).reverse =
      100 * (10 ^ (r + 2) - 10 ^ r - 1) + e := by
    rw [htake4, List.reverse_append, show ([0, e] : List ℕ).reverse = [e, 0] from rfl,
      List.cons_append, List.singleton_append, Nat.ofDigits_cons, Nat.ofDigits_cons,
      ofDigits_nine_block_lo_rev]
    ring
  have hdrop4 : (Nat.digits 10 n).drop (L - (r + 4)) =
      a :: 8 :: (List.replicate r 9 ++ [0, 1]) := by
    apply list_eq_of_ofDigits_eq
    · simp [L]; omega
    · intro x hx; exact digits_lt_ten n x (List.mem_of_mem_drop hx)
    · intro x hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | hx | rfl | rfl
      · exact ha_lt
      · decide
      · rw [List.eq_of_mem_replicate hx]; decide
      · decide
      · decide
    · rw [ofDigits_drop_eq_div, hn_div4, Nat.ofDigits_cons, Nat.ofDigits_cons,
        ofDigits_nine_block_hi]
      ring
  have hrev_mod4 : Nat.reverseDigits 10 n % 10 ^ (r + 4) =
      a * 10 ^ (r + 3) + 8 * 10 ^ (r + 2) + (10 ^ (r + 2) - 99) := by
    rw [(reverseDigits_begins_and_ends n (r + 4) hr4).2, hdrop4, List.reverse_cons,
      List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_append, ofDigits_nine_block_hi_rev,
      Nat.ofDigits_singleton, Nat.ofDigits_singleton]
    simp only [List.length_append, List.length_reverse, List.length_replicate,
      List.length_cons, List.length_nil]
    ring
  have hpb := prefix_bounds n (r + 4) hr4
  rw [h9] at hpb
  have hhi_le : 9 * (n / 10 ^ (L - (r + 4))) ≤
      Nat.ofDigits 10 ((Nat.digits 10 n).take (r + 4)).reverse := by
    have h1 : 9 * (n / 10 ^ (L - (r + 4))) * 10 ^ (L - (r + 4)) <
        (Nat.ofDigits 10 ((Nat.digits 10 n).take (r + 4)).reverse + 1) * 10 ^ (L - (r + 4)) := by
      have := hpb.1; have := hpb.2.2.2; linarith
    have h2 := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hhi_gt : Nat.ofDigits 10 ((Nat.digits 10 n).take (r + 4)).reverse <
      9 * (n / 10 ^ (L - (r + 4)) + 1) := by
    have h1 : Nat.ofDigits 10 ((Nat.digits 10 n).take (r + 4)).reverse * 10 ^ (L - (r + 4)) <
        9 * (n / 10 ^ (L - (r + 4)) + 1) * 10 ^ (L - (r + 4)) := by
      have := hpb.2.1; have := hpb.2.2.1; linarith
    exact Nat.lt_of_mul_lt_mul_right h1
  rw [hn_div4, hlo4_rev] at hhi_le hhi_gt
  have hpow1 : 10 ^ (r + 1) = 10 * 10 ^ r := by rw [pow_succ]; ring
  have hpow2 : 10 ^ (r + 2) = 100 * 10 ^ r := by rw [pow_add]; ring
  have hbound1 : e + 71 < 9 * a := by omega
  have hbound2 : 9 * a ≤ e + 80 := by omega
  have hcong : (9 * e) % 10 = a := by
    have hmod_eq : (9 * (n % 10 ^ (r + 4))) % 10 ^ (r + 4) =
        Nat.reverseDigits 10 n % 10 ^ (r + 4) := by
      rw [h9, Nat.mul_mod_mod]
    rw [hn_mod4, hrev_mod4] at hmod_eq
    have h100 : 100 ≤ 10 ^ (r + 2) := by
      calc (100 : ℕ) = 10 ^ 2 := by decide
        _ ≤ 10 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlhs : 9 * (e * 10 ^ (r + 3) + (10 ^ (r + 2) - 11)) =
        (9 * e) * 10 ^ (r + 3) + (8 * 10 ^ (r + 2) + (10 ^ (r + 2) - 99)) := by
      zify [show 11 ≤ 10 ^ (r + 2) by omega, show 99 ≤ 10 ^ (r + 2) by omega]; ring
    rw [hlhs] at hmod_eq
    have hdiv := congrArg (· / 10 ^ (r + 3)) hmod_eq
    have hrem_lt : 8 * 10 ^ (r + 2) + (10 ^ (r + 2) - 99) < 10 ^ (r + 3) := by
      have hpow3 : 10 ^ (r + 3) = 10 * 10 ^ (r + 2) := by rw [pow_succ]; ring
      omega
    have hpow4 : 10 ^ (r + 4) = 10 ^ (r + 3) * 10 := by rw [pow_succ]
    rw [hpow4] at hdiv
    have hstep1 : ((9 * e) * 10 ^ (r + 3) + (8 * 10 ^ (r + 2) + (10 ^ (r + 2) - 99))) %
        (10 ^ (r + 3) * 10) / 10 ^ (r + 3) = (9 * e) % 10 := by
      rw [Nat.mod_mul_right_div_self, mul_comm (9 * e),
        Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt, add_zero]
    have hstep2 : (a * 10 ^ (r + 3) + 8 * 10 ^ (r + 2) + (10 ^ (r + 2) - 99)) /
        10 ^ (r + 3) = a := by
      rw [add_assoc, mul_comm a, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt,
        add_zero]
    rw [hstep1, hstep2] at hdiv
    exact hdiv
  exact nine_after_eight_decide ⟨a, ha_lt⟩ ⟨e, he_lt⟩ hbound1 hbound2 hcong

end ReverseDivisorComplete

open ReverseDivisorComplete in
/-- **Reverse divisors have quotient $4$ or $9$.** If $n$ is a reverse divisor, then the decimal
reversal of $n$ equals $4n$ or $9n$.

Source: Mohamed Ayad and Rachid Bouchenna, "Which
Integer Divides the Reverse of Any of Its Multiples?",
Theorem 1 (quoted from the literature). -/
theorem reverseDigits_eq_four_or_nine_mul (n : ℕ)
    (h : IsReverseDivisor n) :
    Nat.reverseDigits 10 n = 4 * n ∨ Nat.reverseDigits 10 n = 9 * n := by
  obtain ⟨hn, k, hk, hrev⟩ := h
  have hLpos : 1 ≤ (Nat.digits 10 n).length := by
    have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
    exact List.length_pos_of_ne_nil hne
  have hrevlt : Nat.reverseDigits 10 n < 10 ^ (Nat.digits 10 n).length := by
    have h := ofDigits_lt_pow (Nat.digits 10 n).reverse
      (fun d hd => digits_lt_ten n d (List.mem_reverse.mp hd))
    simpa [Nat.reverseDigits] using h
  have hleading := Nat.base_pow_length_digits_le 10 n (by decide) hn.ne'
  have hk10 : k < 10 := by
    rw [hrev] at hrevlt
    exact Nat.lt_of_mul_lt_mul_right (hrevlt.trans_le hleading)
  let L := (Nat.digits 10 n).length
  let a := n / 10 ^ (L - 1)
  let d := n % 10
  have ha_ge : 1 ≤ a := by
    dsimp [a, L]
    have hpow : 10 ^ L = 10 * 10 ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow] at hleading
    have hpos : 0 < 10 ^ (L - 1) := by positivity
    exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  have ha_lt : a < 10 := by
    have hlt_n := Nat.lt_base_pow_length_digits (b := 10) (by decide) (m := n)
    have hpow : 10 ^ (Nat.digits 10 n).length = 10 * 10 ^ (L - 1) := by
      dsimp only [L]; rw [← pow_succ']; congr 1; omega
    dsimp only [a]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  have hd_lt : d < 10 := Nat.mod_lt n (by decide)
  have hpb := prefix_bounds n 1 hLpos
  rw [hrev] at hpb
  have htake1 : Nat.ofDigits 10 ((Nat.digits 10 n).take 1).reverse = d := by
    have h1 : ((Nat.digits 10 n).take 1).length = 1 := by simp [hLpos]
    cases hlist : (Nat.digits 10 n).take 1 with
    | nil => simp [hlist] at h1
    | cons x t =>
      cases t with
      | nil =>
        have hval := ofDigits_take_eq_mod n 1
        rw [hlist] at hval
        simpa [d] using hval
      | cons _ _ => simp [hlist] at h1
  rw [htake1] at hpb
  have hka_le : k * a ≤ d := by
    have h1 : k * a * 10 ^ (L - 1) < (d + 1) * 10 ^ (L - 1) := by
      have hp1 := hpb.1; have hp4 := hpb.2.2.2
      dsimp only [a, L] at hp1 hp4 ⊢; nlinarith
    have h2 := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hd_lt_ka : d < k * (a + 1) := by
    have h1 : d * 10 ^ (L - 1) < k * (a + 1) * 10 ^ (L - 1) := by
      have hp2 := hpb.2.1; have hp3 := hpb.2.2.1
      dsimp only [a, L] at hp2 hp3 ⊢; nlinarith
    exact Nat.lt_of_mul_lt_mul_right h1
  have hcong : (k * d) % 10 = a := by
    have hmod := (reverseDigits_begins_and_ends n 1 hLpos).2
    have hdrop1 : Nat.ofDigits 10 ((Nat.digits 10 n).drop (L - 1)).reverse = a := by
      have h1 : ((Nat.digits 10 n).drop (L - 1)).length = 1 := by simp [L]; omega
      cases hlist : (Nat.digits 10 n).drop (L - 1) with
      | nil => simp [hlist] at h1
      | cons x t =>
        cases t with
        | nil =>
          have hval := ofDigits_drop_eq_div n (L - 1)
          rw [hlist] at hval
          simpa [a] using hval
        | cons _ _ => simp [hlist] at h1
    rw [hrev, pow_one, hdrop1] at hmod
    simpa [d, Nat.mul_mod_mod] using hmod
  rcases quotient_four_or_nine_decide ⟨k, hk10⟩ ⟨a, ha_lt⟩ ⟨d, hd_lt⟩ hk ha_ge hka_le hd_lt_ka
      hcong with hk4 | hk9
  · change k = 4 at hk4; left; rw [hrev, hk4]
  · change k = 9 at hk9; right; rw [hrev, hk9]

open ReverseDivisorComplete in
/-- **Lemma 3**: a non-basic reverse divisor `n` with
quotient `9` begins and ends with the same block
`S_r = 10 9^r 89 = 11 (10^{r+2} - 1)`; if `r = 0`, then
`(11 n)*` begins with `97` and ends with `11`, and if
`r ≥ 1`, then `((10^{r+1} + 1) n)*` (the multiplier
`1 0^r 1`) begins with `98 9^{r-1} 8 = 99·10^r - 2` and
ends with `0^r 11`.

Source: Mohamed Ayad and Rachid Bouchenna, "Which
Integer Divides the Reverse of Any of Its Multiples?",
INTEGERS 25 (2025), Article A37, Lemma 3 (`integers-2025-A37-lem-3`). "Non-basic
reverse divisor" is read with quotient `9`, as in the
paper's use of the lemma (proof of Proposition 4); for
quotient `4` the literal claim fails (`21782178` does
not begin with any `S_r`). "Begins with the digit
string `p`" is `x = p·10^t + m` with `m < 10^t`; "ends
with" is a remainder modulo a power of `10`. -/
theorem reverseDivisor_nine_nonbasic_blocks (n : ℕ)
    (h9 : Nat.reverseDigits 10 n = 9 * n) (hpos : 0 < n)
    (hnb : ∀ r : ℕ, n ≠ 11 * (10 ^ (r + 2) - 1)) :
    (∃ r : ℕ, (∃ t m : ℕ, m < 10 ^ t ∧ n = (11 * (10 ^ (r + 2) - 1)) * 10 ^ t + m) ∧
        n % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1)) ∧
      ∀ r : ℕ, (∃ t m : ℕ, m < 10 ^ t ∧ n = (11 * (10 ^ (r + 2) - 1)) * 10 ^ t + m) →
        n % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1) →
        (r = 0 → (∃ t m : ℕ, m < 10 ^ t ∧ Nat.reverseDigits 10 (11 * n) = 97 * 10 ^ t + m) ∧
            Nat.reverseDigits 10 (11 * n) % 100 = 11) ∧
        (1 ≤ r → (∃ t m : ℕ,
            m < 10 ^ t ∧ Nat.reverseDigits 10 ((10 ^ (r + 1) + 1) * n) =
            (99 * 10 ^ r - 2) * 10 ^ t + m) ∧
            Nat.reverseDigits 10 ((10 ^ (r + 1) + 1) * n) % 10 ^ (r + 2) = 11) := by
  have his : IsReverseDivisor n := ⟨hpos, 9, by decide, h9⟩
  -- Since `n` is non-basic with quotient 9, `n` has at least 8 decimal digits.
  have hL8 : 8 ≤ (Nat.digits 10 n).length := by
    by_contra hlt
    have h7 : (Nat.digits 10 n).length ≤ 7 := by omega
    rcases eq_basic_of_length_le_seven n his h7 with h11 | h22
    · by_cases hL4 : 4 ≤ (Nat.digits 10 n).length
      · exact hnb ((Nat.digits 10 n).length - 4) (by
          rw [show (Nat.digits 10 n).length - 4 + 2 = (Nat.digits 10 n).length - 2 by omega]
          exact h11)
      · have : (Nat.digits 10 n).length ≤ 3 := by omega
        -- For `L ≤ 3`, `11 * (10^(L-2) - 1)` is either `0` or `99`, neither has `rev = 9 * n`.
        interval_cases hL : (Nat.digits 10 n).length <;> norm_num at h11
        · omega
        · omega
        · omega
        · rw [h11] at h9; exact absurd h9 (by decide)
    · -- If `n = 22 * (10^(L-2) - 1)`, then `rev n = 4 * n ≠ 9 * n`.
      by_cases hL4 : 4 ≤ (Nat.digits 10 n).length
      · have h4 := (basic_reverseDivisors ((Nat.digits 10 n).length - 2) (by omega)).2.2.2
        rw [← h22, h9] at h4
        omega
      · interval_cases hL : (Nat.digits 10 n).length <;> norm_num at h22
        · omega
        · omega
        · omega
        · rw [h22] at h9; exact absurd h9 (by decide)
  let L := (Nat.digits 10 n).length
  constructor
  · -- Part 1: Find `r` such that `n` begins and ends with `S_r = 11 * (10^(r+2) - 1)`.
    -- First establish the base case `j = 0`: `n` begins with `10` and ends with `89`.
    have hbase0 : n % 100 = 89 ∧ n / 10 ^ (L - 2) = 10 := by
      -- First digit pair `(a₀, d₀) = (1, 9)`.
      have h1 : n / 10 ^ (L - 1) = 1 ∧ n % 10 = 9 := by
        let a := n / 10 ^ (L - 1)
        let d := n % 10
        have ha_ge : 1 ≤ a := by
          have hleading := Nat.base_pow_length_digits_le 10 n (by decide) hpos.ne'
          have hpow : 10 ^ L = 10 * 10 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
          rw [hpow] at hleading
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have ha_lt : a < 10 := by
          have hlt_n := Nat.lt_base_pow_length_digits (b := 10) (by decide) (m := n)
          have hpow : 10 ^ (Nat.digits 10 n).length = 10 * 10 ^ (L - 1) := by
            dsimp only [L]; rw [← pow_succ']; congr 1; omega
          dsimp only [a]
          exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
        have hd_lt : d < 10 := Nat.mod_lt n (by decide)
        have hpb := prefix_bounds n 1 (by omega)
        rw [h9] at hpb
        have htake1 : Nat.ofDigits 10 ((Nat.digits 10 n).take 1).reverse = d := by
          have hlen1 : ((Nat.digits 10 n).take 1).length = 1 := by simp; omega
          cases hlist : (Nat.digits 10 n).take 1 with
          | nil => simp [hlist] at hlen1
          | cons x t =>
            cases t with
            | nil =>
              have hval := ofDigits_take_eq_mod n 1
              rw [hlist] at hval; simpa [d] using hval
            | cons _ _ => simp [hlist] at hlen1
        rw [htake1] at hpb
        have hle : 9 * a ≤ d := by
          have := Nat.lt_of_mul_lt_mul_right (show 9 * a * 10 ^ (L - 1) < (d + 1) * 10 ^ (L - 1) by
            have hp1 := hpb.1; have hp4 := hpb.2.2.2
            dsimp only [a, L] at hp1 hp4 ⊢; nlinarith)
          omega
        have hgt : d < 9 * (a + 1) :=
          Nat.lt_of_mul_lt_mul_right (show d * 10 ^ (L - 1) < 9 * (a + 1) * 10 ^ (L - 1) by
            have hp2 := hpb.2.1; have hp3 := hpb.2.2.1
            dsimp only [a, L] at hp2 hp3 ⊢; nlinarith)
        have hcong : (9 * d) % 10 = a := by
          have hmod := (reverseDigits_begins_and_ends n 1 (by omega)).2
          have hdrop1 : Nat.ofDigits 10 ((Nat.digits 10 n).drop (L - 1)).reverse = a := by
            have hlen1 : ((Nat.digits 10 n).drop (L - 1)).length = 1 := by simp [L]; omega
            cases hlist : (Nat.digits 10 n).drop (L - 1) with
            | nil => simp [hlist] at hlen1
            | cons x t =>
              cases t with
              | nil =>
                have hval := ofDigits_drop_eq_div n (L - 1)
                rw [hlist] at hval; simpa [a] using hval
              | cons _ _ => simp [hlist] at hlen1
          rw [h9, pow_one, hdrop1] at hmod
          simpa [d, Nat.mul_mod_mod] using hmod
        exact nine_first_digits_decide ⟨a, ha_lt⟩ ⟨d, hd_lt⟩ ha_ge hle hgt hcong
      -- Second digit pair `(a₁, d₁) = (0, 8)`.
      let a₁ := (n / 10 ^ (L - 2)) % 10
      let d₁ := (n / 10) % 10
      have ha₁_lt : a₁ < 10 := Nat.mod_lt _ (by decide)
      have hd₁_lt : d₁ < 10 := Nat.mod_lt _ (by decide)
      have hn_mod2 : n % 100 = 10 * d₁ + 9 := by
        have hdm := Nat.div_add_mod (n % 100) 10
        have hdiv : n % 100 / 10 = d₁ := by
          have := Nat.mod_mul_right_div_self n 10 10; simpa using this
        have hmod10 : n % 100 % 10 = 9 := by
          rw [show (100 : ℕ) = 10 * 10 by decide, Nat.mod_mul_right_mod]; exact h1.2
        rw [hdiv, hmod10] at hdm; linarith
      have hn_div2 : n / 10 ^ (L - 2) = 10 + a₁ := by
        have hpow : 10 ^ (L - 1) = 10 ^ (L - 2) * 10 := by rw [← pow_succ]; congr 1; omega
        have h := Nat.div_add_mod (n / 10 ^ (L - 2)) 10
        rw [Nat.div_div_eq_div_mul, ← hpow, h1.1] at h; dsimp only [a₁]; linarith
      have htake2 : (Nat.digits 10 n).take 2 = [9, d₁] := by
        apply list_eq_of_ofDigits_eq
        · simp; omega
        · intro x hx; exact digits_lt_ten n x (List.mem_of_mem_take hx)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        · rw [ofDigits_take_eq_mod, show (10 ^ 2 : ℕ) = 100 by decide, hn_mod2]
          simp [Nat.ofDigits_cons]; ring
      have hdrop2 : (Nat.digits 10 n).drop (L - 2) = [a₁, 1] := by
        apply list_eq_of_ofDigits_eq
        · simp [L]; omega
        · intro x hx; exact digits_lt_ten n x (List.mem_of_mem_drop hx)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        · rw [ofDigits_drop_eq_div, hn_div2]; simp [Nat.ofDigits_cons]
          ring
      have hpb := prefix_bounds n 2 (by omega)
      rw [h9, htake2] at hpb
      have hlo2 : Nat.ofDigits 10 [9, d₁].reverse = 90 + d₁ := by
        simp [Nat.ofDigits_cons]; ring
      dsimp only [L] at hn_div2
      dsimp only at hpb
      rw [hlo2, hn_div2] at hpb
      have hle : 9 * (10 + a₁) ≤ 90 + d₁ := by
        have := Nat.lt_of_mul_lt_mul_right
          (show 9 * (10 + a₁) * 10 ^ (L - 2) < (90 + d₁ + 1) * 10 ^ (L - 2) by
            have := hpb.1; have := hpb.2.2.2; nlinarith)
        omega
      have hgt : 90 + d₁ < 9 * (10 + a₁ + 1) :=
        Nat.lt_of_mul_lt_mul_right
          (show (90 + d₁) * 10 ^ (L - 2) < 9 * (10 + a₁ + 1) * 10 ^ (L - 2) by
            have := hpb.2.1; have := hpb.2.2.1; nlinarith)
      have hcong : (9 * (10 * d₁ + 9)) % 100 = 10 * a₁ + 1 := by
        have hmod := (reverseDigits_begins_and_ends n 2 (by omega)).2
        rw [h9, hdrop2, show (10 ^ 2 : ℕ) = 100 by decide] at hmod
        have hrev2 : Nat.ofDigits 10 [a₁, 1].reverse = 10 * a₁ + 1 := by
          simp [Nat.ofDigits_cons]; ring
        rw [hrev2] at hmod
        rw [← hn_mod2, Nat.mul_mod_mod]; exact hmod
      obtain ⟨ha₁0, hd₁8⟩ := nine_second_digits_decide ⟨a₁, ha₁_lt⟩ ⟨d₁, hd₁_lt⟩ hle hgt hcong
      change a₁ = 0 at ha₁0
      change d₁ = 8 at hd₁8
      exact ⟨by rw [hn_mod2, hd₁8], by rw [hn_div2, ha₁0]⟩
    -- Walk `j` forward while the next pair is `(9, 9)`; it must hit `(8, 0)` before `j + 3 > L`.
    have hwalk : ∀ j : ℕ, j + 2 ≤ L →
        n % 10 ^ (j + 2) = 10 ^ (j + 2) - 11 →
        n / 10 ^ (L - (j + 2)) = 10 ^ (j + 1) + 10 ^ j - 1 →
        ∃ r : ℕ, r + 4 ≤ L ∧
          n % 10 ^ (r + 3) = 10 ^ (r + 2) - 11 ∧
          n / 10 ^ (L - (r + 3)) = 10 * (10 ^ (r + 1) + 10 ^ r - 1) + 8 := by
      -- Induct on `L - (j + 2)`.
      intro j
      generalize hrem : L - (j + 2) = rem
      induction rem using Nat.strong_induction_on generalizing j with
      | _ rem ih =>
        intro hj2 hlo hhi
        rw [← hrem] at hhi
        by_cases hrem0 : rem = 0
        · -- Then `j + 2 = L`, impossible since `10^(j+1) + 10^j - 1 < 10^(j+2) - 11`.
          exfalso
          have hL_eq : L = j + 2 := by omega
          have hlt_n : n < 10 ^ (j + 2) := by
            rw [← hL_eq]; exact Nat.lt_base_pow_length_digits (b := 10) (by decide)
          rw [Nat.mod_eq_of_lt hlt_n] at hlo
          rw [show L - (j + 2) = 0 by omega, pow_zero, Nat.div_one] at hhi
          have h10j : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by decide)
          have hpow1 : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ]; ring
          have hpow2 : 10 ^ (j + 2) = 100 * 10 ^ j := by rw [pow_add]; ring
          omega
        · have hj3 : j + 3 ≤ L := by omega
          have hpair := nine_next_pair h9 hj3 hlo hhi
          have hn_mod3 : n % 10 ^ (j + 3) =
              ((n / 10 ^ (j + 2)) % 10) * 10 ^ (j + 2) + (10 ^ (j + 2) - 11) := by
            have hpow : 10 ^ (j + 3) = 10 ^ (j + 2) * 10 := by rw [pow_succ]
            have hdm := Nat.div_add_mod (n % 10 ^ (j + 3)) (10 ^ (j + 2))
            rw [hpow, Nat.mod_mul_right_mod, hlo] at hdm
            have hdiv : n % (10 ^ (j + 2) * 10) / 10 ^ (j + 2) = (n / 10 ^ (j + 2)) % 10 :=
              Nat.mod_mul_right_div_self n (10 ^ (j + 2)) 10
            rw [hpow]; rw [hdiv] at hdm; linarith
          have hn_div3 : n / 10 ^ (L - (j + 3)) =
              10 * (10 ^ (j + 1) + 10 ^ j - 1) + (n / 10 ^ (L - (j + 3))) % 10 := by
            have hpow : 10 ^ (L - (j + 2)) = 10 ^ (L - (j + 3)) * 10 := by
              rw [← pow_succ]; congr 1; omega
            have h := Nat.div_add_mod (n / 10 ^ (L - (j + 3))) 10
            rw [Nat.div_div_eq_div_mul, ← hpow, hhi] at h; linarith
          rcases hpair with ⟨ha9, hd9⟩ | ⟨ha8, hd0⟩
          · -- `(9, 9)`: advance `j` to `j + 1`!
            have hlo' : n % 10 ^ (j + 1 + 2) = 10 ^ (j + 1 + 2) - 11 := by
              rw [show j + 1 + 2 = j + 3 by omega, hn_mod3, hd9]
              have h100 : 100 ≤ 10 ^ (j + 2) := by
                calc (100 : ℕ) = 10 ^ 2 := by decide
                  _ ≤ 10 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
              have hpow : 10 ^ (j + 3) = 10 * 10 ^ (j + 2) := by rw [pow_succ]; ring
              omega
            have hhi' : n / 10 ^ (L - (j + 1 + 2)) = 10 ^ (j + 1 + 1) + 10 ^ (j + 1) - 1 := by
              rw [show j + 1 + 2 = j + 3 by omega, hn_div3, ha9]
              have h10j : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by decide)
              have hpow1 : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ]; ring
              have hpow2 : 10 ^ (j + 1 + 1) = 100 * 10 ^ j := by rw [pow_add]; ring
              omega
            exact ih (L - (j + 1 + 2)) (by omega) (j + 1) rfl hj3 hlo' hhi'
          · -- `(8, 0)`: we found `r = j`! Check `j + 4 ≤ L`.
            rw [hd0, zero_mul, zero_add] at hn_mod3
            rw [ha8] at hn_div3
            have hj4 : j + 4 ≤ L := by
              by_contra hlt
              have hL_eq : L = j + 3 := by omega
              have hlt_n : n < 10 ^ (j + 3) := by
                rw [← hL_eq]; exact Nat.lt_base_pow_length_digits (b := 10) (by decide)
              rw [Nat.mod_eq_of_lt hlt_n] at hn_mod3
              rw [show L - (j + 3) = 0 by omega, pow_zero, Nat.div_one] at hn_div3
              have h10j : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by decide)
              have hpow1 : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ]; ring
              have hpow2 : 10 ^ (j + 2) = 100 * 10 ^ j := by rw [pow_add]; ring
              omega
            exact ⟨j, hj4, hn_mod3, hn_div3⟩
    obtain ⟨r, hr4, hlo3, hhi3⟩ := hwalk 0 (by omega) hbase0.1 hbase0.2
    obtain ⟨ha9, he1⟩ := nine_after_eight_pair h9 hr4 hlo3 hhi3
    have hSr_lo : n % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1) := by
      have hpow : 10 ^ (r + 4) = 10 ^ (r + 3) * 10 := by rw [pow_succ]
      have hdm := Nat.div_add_mod (n % 10 ^ (r + 4)) (10 ^ (r + 3))
      rw [hpow, Nat.mod_mul_right_mod, hlo3] at hdm
      have hdiv : n % (10 ^ (r + 3) * 10) / 10 ^ (r + 3) = (n / 10 ^ (r + 3)) % 10 :=
        Nat.mod_mul_right_div_self n (10 ^ (r + 3)) 10
      rw [hpow]
      rw [hdiv, he1] at hdm
      have h10r : 1 ≤ 10 ^ r := Nat.one_le_pow r 10 (by decide)
      have hpow2 : 10 ^ (r + 2) = 100 * 10 ^ r := by rw [pow_add]; ring
      have hpow3 : 10 ^ (r + 3) = 1000 * 10 ^ r := by rw [pow_add]; ring
      omega
    have hSr_hi : n / 10 ^ (L - (r + 4)) = 11 * (10 ^ (r + 2) - 1) := by
      have hpow : 10 ^ (L - (r + 3)) = 10 ^ (L - (r + 4)) * 10 := by
        rw [← pow_succ]; congr 1; omega
      have h := Nat.div_add_mod (n / 10 ^ (L - (r + 4))) 10
      rw [Nat.div_div_eq_div_mul, ← hpow, hhi3, ha9] at h
      have h10r : 1 ≤ 10 ^ r := Nat.one_le_pow r 10 (by decide)
      have hpow1 : 10 ^ (r + 1) = 10 * 10 ^ r := by rw [pow_succ]; ring
      have hpow2 : 10 ^ (r + 2) = 100 * 10 ^ r := by rw [pow_add]; ring
      omega
    refine ⟨r, ⟨L - (r + 4), n % 10 ^ (L - (r + 4)), Nat.mod_lt n (by positivity), ?_⟩, hSr_lo⟩
    have hdm := Nat.div_add_mod n (10 ^ (L - (r + 4)))
    rw [hSr_hi, mul_comm] at hdm
    exact hdm.symm
  · -- Part 2: Given `n` begins and ends with `S_r = 11 * (10^(r+2) - 1)`, prove the multiplier
    -- reversal leading/trailing blocks for `r = 0` and `1 ≤ r`.
    rintro r ⟨t, m, hm, hnt⟩ hmod
    constructor
    · -- Case `r = 0`: `11 * n` has reversal starting with `97` and ending with `11`.
      rintro rfl
      norm_num at hnt hmod
      have h11_lo : 11 * 10 ^ (t + 3) ≤ 11 * n := by
        rw [hnt, pow_add]; nlinarith
      have h11_hi : 11 * n < 12 * 10 ^ (t + 3) := by
        rw [hnt, pow_add]; nlinarith
      have hend : Nat.reverseDigits 10 (11 * n) % 100 = 11 := by
        have h := reverseDigits_mod_of_prefix (x := 11 * n) (p := 11) (s := t + 3) (j := 2)
          (by decide) (by decide) (by decide) h11_lo h11_hi
        have h11rev : Nat.reverseDigits 10 11 = 11 := by decide
        rwa [h11rev] at h
      have hlen11 : 2 ≤ (Nat.digits 10 (11 * n)).length := by
        have h := digits_length_of_bounds (x := 11 * n) (k := t + 4)
          (by rw [show t + 4 = (t + 3) + 1 by omega, pow_succ]; linarith)
          (by rw [show t + 4 + 1 = (t + 3) + 2 by omega, pow_add]; linarith)
        omega
      have hmod100 : (11 * n) % 100 = 79 := by
        have h1 : n % 100 = 89 := by
          have := congrArg (· % 100) hmod
          rw [show (10000 : ℕ) = 100 * 100 by decide, Nat.mod_mul_right_mod] at this
          simpa using this
        rw [Nat.mul_mod, h1]
      have htake2 : (Nat.digits 10 (11 * n)).take 2 = [9, 7] := by
        apply list_eq_of_ofDigits_eq
        · simp [hlen11]
        · intro x hx; exact digits_lt_ten (11 * n) x (List.mem_of_mem_take hx)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> decide
        · rw [ofDigits_take_eq_mod, show (10 ^ 2 : ℕ) = 100 by decide, hmod100]
          decide
      have hbeg := (reverseDigits_begins_and_ends (11 * n) 2 hlen11).1
      rw [htake2] at hbeg
      have h97 : Nat.ofDigits 10 [9, 7].reverse = 97 := by decide
      rw [h97] at hbeg
      exact ⟨hbeg, hend⟩
    · -- Case `1 ≤ r`: `(10^(r+1) + 1) * n` has reversal starting with `99 * 10^r - 2` and
      -- ending with `11` mod `10^(r+2)`.
      intro hr1
      let M := 10 ^ (r + 1) + 1
      let S := 11 * (10 ^ (r + 2) - 1)
      have h10r : 1 ≤ 10 ^ r := Nat.one_le_pow r 10 (by decide)
      have h10t : 1 ≤ 10 ^ t := Nat.one_le_pow t 10 (by decide)
      have hM_lo : (11 * 10 ^ r) * 10 ^ (t + r + 3) ≤ M * n := by
        have hS_mul : M * S = 11 * 10 ^ (2 * r + 3) + 99 * 10 ^ (r + 1) - 11 := by
          dsimp [M, S]
          have h1 : 1 ≤ 10 ^ (r + 2) := Nat.one_le_pow _ 10 (by decide)
          have h2 : 11 ≤ 11 * 10 ^ (2 * r + 3) + 99 * 10 ^ (r + 1) := by
            have : 1 ≤ 10 ^ (2 * r + 3) := Nat.one_le_pow _ 10 (by decide); omega
          zify [h1, h2]
          have hpow1 : (10 : ℤ) ^ (r + 2) = 10 * 10 ^ (r + 1) := by rw [pow_succ]; ring
          have hpow2 : (10 : ℤ) ^ (2 * r + 3) = 10 ^ (r + 1) * 10 ^ (r + 2) := by
            rw [← pow_add]; congr 1; omega
          nlinarith
        have hpow_eq : (11 * 10 ^ r) * 10 ^ (t + r + 3) = 11 * 10 ^ (2 * r + 3) * 10 ^ t := by
          have : 10 ^ r * 10 ^ (t + r + 3) = 10 ^ (2 * r + 3) * 10 ^ t := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc (11 * 10 ^ r) * 10 ^ (t + r + 3)
              = 11 * (10 ^ r * 10 ^ (t + r + 3)) := by ring
            _ = 11 * (10 ^ (2 * r + 3) * 10 ^ t) := by rw [this]
            _ = 11 * 10 ^ (2 * r + 3) * 10 ^ t := by ring
        have h99 : 11 ≤ 99 * 10 ^ (r + 1) := by
          have : 1 ≤ 10 ^ (r + 1) := Nat.one_le_pow _ 10 (by decide); omega
        rw [hpow_eq, hnt]
        calc 11 * 10 ^ (2 * r + 3) * 10 ^ t
            ≤ M * S * 10 ^ t := Nat.mul_le_mul_right _ (by omega)
          _ ≤ M * (S * 10 ^ t + m) := by nlinarith
      have hM_hi : M * n < (11 * 10 ^ r + 1) * 10 ^ (t + r + 3) := by
        have hS1_mul : M * (S + 1) = 11 * 10 ^ (2 * r + 3) + 100 * 10 ^ (r + 1) - 10 := by
          dsimp [M, S]
          have h1 : 1 ≤ 10 ^ (r + 2) := Nat.one_le_pow _ 10 (by decide)
          have h2 : 10 ≤ 11 * 10 ^ (2 * r + 3) + 100 * 10 ^ (r + 1) := by
            have : 1 ≤ 10 ^ (2 * r + 3) := Nat.one_le_pow _ 10 (by decide); omega
          zify [h1, h2]
          have hpow1 : (10 : ℤ) ^ (r + 2) = 10 * 10 ^ (r + 1) := by rw [pow_succ]; ring
          have hpow2 : (10 : ℤ) ^ (2 * r + 3) = 10 ^ (r + 1) * 10 ^ (r + 2) := by
            rw [← pow_add]; congr 1; omega
          nlinarith
        have hpow_eq : (11 * 10 ^ r + 1) * 10 ^ (t + r + 3) =
            (11 * 10 ^ (2 * r + 3) + 100 * 10 ^ (r + 1)) * 10 ^ t := by
          have h1 : 10 ^ r * 10 ^ (t + r + 3) = 10 ^ (2 * r + 3) * 10 ^ t := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have h2 : 10 ^ (t + r + 3) = 100 * 10 ^ (r + 1) * 10 ^ t := by
            have : (100 : ℕ) = 10 ^ 2 := by decide
            rw [this, ← pow_add, ← pow_add]; congr 1; omega
          calc (11 * 10 ^ r + 1) * 10 ^ (t + r + 3)
              = 11 * (10 ^ r * 10 ^ (t + r + 3)) + 10 ^ (t + r + 3) := by ring
            _ = 11 * (10 ^ (2 * r + 3) * 10 ^ t) + 100 * 10 ^ (r + 1) * 10 ^ t := by rw [h1, h2]
            _ = (11 * 10 ^ (2 * r + 3) + 100 * 10 ^ (r + 1)) * 10 ^ t := by ring
        rw [hpow_eq, hnt]
        have hlt_n : S * 10 ^ t + m < (S + 1) * 10 ^ t := by nlinarith
        have hM_pos : 0 < M := by dsimp [M]; positivity
        calc M * (S * 10 ^ t + m)
            < M * ((S + 1) * 10 ^ t) := Nat.mul_lt_mul_of_pos_left hlt_n hM_pos
          _ = M * (S + 1) * 10 ^ t := by ring
          _ ≤ (11 * 10 ^ (2 * r + 3) + 100 * 10 ^ (r + 1)) * 10 ^ t :=
              Nat.mul_le_mul_right _ (by omega)
      have hp_lo : 10 ^ (r + 2 - 1) ≤ 11 * 10 ^ r := by
        rw [show r + 2 - 1 = r + 1 by omega, pow_succ]; omega
      have hp_hi : 11 * 10 ^ r < 10 ^ (r + 2) := by
        rw [pow_add]; norm_num; omega
      have hend : Nat.reverseDigits 10 (M * n) % 10 ^ (r + 2) = 11 := by
        rw [reverseDigits_mod_of_prefix (x := M * n) (p := 11 * 10 ^ r) (s := t + r + 3)
          (j := r + 2) (by omega) hp_lo hp_hi hM_lo hM_hi]
        -- `reverseDigits 10 (11 * 10 ^ r) = 11`.
        have hof : Nat.ofDigits 10 (List.replicate r 0 ++ [1, 1]) = 11 * 10 ^ r := by
          rw [Nat.ofDigits_append, ofDigits_replicate_zero r, List.length_replicate,
            Nat.ofDigits_cons, Nat.ofDigits_singleton]
          ring
        have hdig' : Nat.digits 10 (11 * 10 ^ r) = List.replicate r 0 ++ [1, 1] := by
          rw [← hof]
          apply Nat.digits_ofDigits 10 (by decide)
          · intro x hx
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with hx | rfl | rfl
            · rw [List.eq_of_mem_replicate hx]; decide
            · decide
            · decide
          · intro hne
            rw [List.getLast_append_of_right_ne_nil _ _ (by simp)]
            decide
        rw [Nat.reverseDigits, hdig', List.reverse_append, List.reverse_replicate,
          Nat.ofDigits_append, ofDigits_replicate_zero r]
        simp [Nat.ofDigits_cons]
      -- Now prove the "begins with `99 * 10 ^ r - 2`" part!
      have hlenM : r + 2 ≤ (Nat.digits 10 (M * n)).length := by
        have hx_lo' : 10 ^ (t + 2 * r + 4) ≤ M * n := by
          have : 10 ^ (t + 2 * r + 4) = 10 ^ (r + 1) * 10 ^ (t + r + 3) := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          exact le_trans (Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)) hM_lo
        have hx_hi' : M * n < 10 ^ (t + 2 * r + 5) := by
          have : 10 ^ (t + 2 * r + 5) = 10 ^ (r + 2) * 10 ^ (t + r + 3) := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          exact lt_of_lt_of_le hM_hi (Nat.mul_le_mul_right _ (by rw [pow_add]; norm_num; omega))
        have h := digits_length_of_bounds hx_lo' hx_hi'
        omega
      have hmodM : (M * n) % 10 ^ (r + 2) = 9 * 10 ^ (r + 1) - 11 := by
        have hmod2 : n % 10 ^ (r + 2) = 10 ^ (r + 2) - 11 := by
          have h1 := congrArg (· % 10 ^ (r + 2)) hmod
          rw [show 10 ^ (r + 4) = 10 ^ (r + 2) * 100 by rw [pow_add]; ring,
            Nat.mod_mul_right_mod] at h1
          rw [h1]
          have h100 : 100 ≤ 10 ^ (r + 2) := by
            calc (100 : ℕ) = 10 ^ 2 := by decide
              _ ≤ 10 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have hS_eq : 11 * (10 ^ (r + 2) - 1) =
              10 * 10 ^ (r + 2) + (10 ^ (r + 2) - 11) := by omega
          rw [hS_eq, mul_comm 10, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [← Nat.mul_mod_mod, hmod2]
        have h10r1 : 100 ≤ 10 ^ (r + 1) := by
          calc (100 : ℕ) = 10 ^ 2 := by decide
            _ ≤ 10 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow2 : 10 ^ (r + 2) = 10 * 10 ^ (r + 1) := by rw [pow_succ]; ring
        have hprod : M * (10 ^ (r + 2) - 11) =
            (10 ^ (r + 1) - 1) * 10 ^ (r + 2) + (9 * 10 ^ (r + 1) - 11) := by
          dsimp [M]
          zify [show 11 ≤ 10 ^ (r + 2) by omega, show 1 ≤ 10 ^ (r + 1) by omega,
            show 11 ≤ 9 * 10 ^ (r + 1) by omega]
          nlinarith
        rw [hprod, mul_comm (10 ^ (r + 1) - 1), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)]
      have htakeM : (Nat.digits 10 (M * n)).take (r + 2) =
          [9, 8] ++ List.replicate (r - 1) 9 ++ [8] := by
        apply list_eq_of_ofDigits_eq
        · simp [hlenM]; omega
        · intro x hx; exact digits_lt_ten (M * n) x (List.mem_of_mem_take hx)
        · intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with ((rfl | rfl) | hx) | rfl
          · decide
          · decide
          · rw [List.eq_of_mem_replicate hx]; decide
          · decide
        · rw [ofDigits_take_eq_mod, hmodM, Nat.ofDigits_append, ofDigits_nine_block_lo,
            Nat.ofDigits_singleton]
          have hlen_eq : ([9, 8] ++ List.replicate (r - 1) 9).length = r + 1 := by simp; omega
          rw [hlen_eq, show r - 1 + 2 = r + 1 by omega]
          have h100 : 100 ≤ 10 ^ (r + 1) := by
            calc (100 : ℕ) = 10 ^ 2 := by decide
              _ ≤ 10 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hbeg := (reverseDigits_begins_and_ends (M * n) (r + 2) hlenM).1
      rw [htakeM] at hbeg
      have hrev_val : Nat.ofDigits 10 (([9, 8] ++ List.replicate (r - 1) 9 ++ [8]).reverse) =
          99 * 10 ^ r - 2 := by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
          Nat.ofDigits_cons, ofDigits_nine_block_lo_rev]
        have hsub : r - 1 + 2 = r + 1 := by omega
        rw [hsub]
        have h10_r1 : 10 ^ (r - 1) * 10 = 10 ^ r := by rw [← pow_succ]; congr 1; omega
        have h10_r2 : 10 ^ (r + 1) = 10 * 10 ^ r := by rw [pow_succ]; ring
        have h1 : 1 ≤ 10 ^ (r - 1) := Nat.one_le_pow _ 10 (by decide)
        omega
      rw [hrev_val] at hbeg
      exact ⟨hbeg, hend⟩

end MathlibExt.NumberTheory.Digits.ReverseDivisorWanted
