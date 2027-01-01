/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.Encoding
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Ring

/-!
# Scanning token lists of LTL formulas

The token list of an LTL formula (`Cslib.LTL.Formula.tokens`) is read from left to right with a
counter of the formulas still to be read. This gives raw polynomial-time tests and maps on lists
of natural numbers:

* `isFormula`: whether a list is the token list of a formula (`isFormula_iff`);
* `firstLength`: the number of tokens of the first formula of a list (`firstLength_tokens`).

The tokens of truth, negation, conjunction, next and until are `2`, `6`, `12`, `20` and `30`, and
the token of the atom `a` is `a * a`.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete

open MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.LTL

set_option autoImplicit false

/-! ### Tokens -/

-- The number of formulas which follow a token as arguments.
private def arity (t : ℕ) : ℕ :=
  if t = 12 then 2 else if t = 30 then 2 else if t = 6 then 1 else if t = 20 then 1 else 0

private def isToken (t : ℕ) : Bool :=
  decide (t ∈ [2, 6, 12, 20, 30]) || decide (Nat.sqrt t * Nat.sqrt t = t)

/-- **Atom tokens are squares.** For every natural number $a$, the number `Nat.pair 0 a`, which is
the token of the atom $a$, equals $a^2$. -/
public theorem pair_zero (a : ℕ) : Nat.pair 0 a = a * a := by
  rcases Nat.eq_zero_or_pos a with rfl | h <;> simp [Nat.pair, *]

/-- **Atom tokens differ from the other tokens.** For every natural number $a$, the square $a^2$ is
none of the numbers $2$, $6$, $12$, $20$ and $30$, which are the tokens of truth, negation,
conjunction, next and until. -/
public theorem mul_self_ne (a : ℕ) :
    a * a ≠ 2 ∧ a * a ≠ 6 ∧ a * a ≠ 12 ∧ a * a ≠ 20 ∧ a * a ≠ 30 := by
  rcases Nat.lt_or_ge a 6 with h | h
  · interval_cases a <;> decide
  · have := Nat.mul_le_mul h h
    omega

private theorem arity_atom (a : ℕ) : arity (a * a) = 0 := by
  obtain ⟨-, h₆, h₁₂, h₂₀, h₃₀⟩ := mul_self_ne a
  simp [arity, *]

private theorem isToken_atom (a : ℕ) : isToken (a * a) = true := by simp [isToken]

/-! ### Reading a list of formulas -/

-- The number of tokens of the first `k` formulas.
private def readLen : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, t :: l => readLen (k + arity t) l + 1

-- Whether a list consists of the tokens of exactly `k` formulas.
private def isFormulas : ℕ → List ℕ → Bool
  | k, [] => decide (k = 0)
  | 0, _ :: _ => false
  | k + 1, t :: l => isToken t && isFormulas (k + arity t) l

private theorem readLen_tokens (φ : Formula ℕ) : ∀ (k : ℕ) (rest : List ℕ),
    readLen (k + 1) (φ.tokens ++ rest) = readLen k rest + φ.tokens.length := by
  induction φ with
  | atom a => intro k rest; simp [Formula.tokens, readLen, pair_zero, arity_atom]
  | top => intro k rest; simp [Formula.tokens, readLen, arity, Nat.pair]
  | not φ ih => intro k rest; simp [Formula.tokens, readLen, arity, Nat.pair, ih]; omega
  | next φ ih => intro k rest; simp [Formula.tokens, readLen, arity, Nat.pair, ih]; omega
  | and φ ψ ih₁ ih₂ =>
    intro k rest
    simp [Formula.tokens, readLen, arity, Nat.pair, ih₁ (k + 1), ih₂]; omega
  | «until» φ ψ ih₁ ih₂ =>
    intro k rest
    simp [Formula.tokens, readLen, arity, Nat.pair, ih₁ (k + 1), ih₂]; omega

private theorem tokens_ne_nil (φ : Formula ℕ) : φ.tokens ≠ [] := by
  cases φ <;> simp [Formula.tokens]

private theorem isFormulas_iff : ∀ (l : List ℕ) (k : ℕ), isFormulas k l = true ↔
    ∃ φs : List (Formula ℕ), φs.length = k ∧ φs.flatMap Formula.tokens = l := by
  intro l
  induction l with
  | nil =>
    intro k
    simp only [isFormulas, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨_ | ⟨φ, φs⟩, rfl, h⟩
      · rfl
      · simp [tokens_ne_nil] at h
  | cons t l ih =>
    rintro (_ | k)
    · simp only [isFormulas, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro φs h
      simp [List.eq_nil_of_length_eq_zero h]
    · simp only [isFormulas, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨ht, φs, hl, h⟩
        simp only [isToken, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
          or_false] at ht
        rcases ht with (rfl | rfl | rfl | rfl | rfl) | ht
        · exact ⟨.top :: φs, by simp [hl, arity], by simp [Formula.tokens, h, Nat.pair]⟩
        · obtain _ | ⟨φ, φs⟩ := φs
          · simp [arity] at hl
          · exact ⟨.not φ :: φs, by simpa [arity] using hl, by
              simpa [Formula.tokens, Nat.pair] using h⟩
        · obtain _ | ⟨φ, _ | ⟨ψ, φs⟩⟩ := φs
          · simp [arity] at hl
          · simp [arity] at hl
          · exact ⟨.and φ ψ :: φs, by simpa [arity] using hl, by
              simpa [Formula.tokens, Nat.pair] using h⟩
        · obtain _ | ⟨φ, φs⟩ := φs
          · simp [arity] at hl
          · exact ⟨.next φ :: φs, by simpa [arity] using hl, by
              simpa [Formula.tokens, Nat.pair] using h⟩
        · obtain _ | ⟨φ, _ | ⟨ψ, φs⟩⟩ := φs
          · simp [arity] at hl
          · simp [arity] at hl
          · exact ⟨.until φ ψ :: φs, by simpa [arity] using hl, by
              simpa [Formula.tokens, Nat.pair] using h⟩
        · rw [← ht, arity_atom] at hl
          exact ⟨.atom t.sqrt :: φs, by simp [hl], by simp [Formula.tokens, h, pair_zero, ht]⟩
      · rintro ⟨_ | ⟨φ, φs⟩, hl, h⟩
        · simp at hl
        cases φ with
        | atom a =>
          simp only [Formula.tokens, List.flatMap_cons, List.cons_append, List.nil_append,
            List.cons.injEq, pair_zero] at h
          obtain ⟨rfl, h⟩ := h
          exact ⟨isToken_atom a, φs, by simpa [arity_atom] using hl, h⟩
        | top =>
          simp only [Formula.tokens, List.flatMap_cons, List.cons_append, List.nil_append,
            List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact ⟨by decide, φs, by simpa [arity, Nat.pair] using hl, h⟩
        | not φ =>
          simp only [Formula.tokens, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact ⟨by decide, φ :: φs, by simpa [arity, Nat.pair] using hl, by simpa using h⟩
        | next φ =>
          simp only [Formula.tokens, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact ⟨by decide, φ :: φs, by simpa [arity, Nat.pair] using hl, by simpa using h⟩
        | and φ ψ =>
          simp only [Formula.tokens, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact ⟨by decide, φ :: ψ :: φs, by simpa [arity, Nat.pair] using hl, by simpa using h⟩
        | «until» φ ψ =>
          simp only [Formula.tokens, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact ⟨by decide, φ :: ψ :: φs, by simpa [arity, Nat.pair] using hl, by simpa using h⟩

/-! ### Square roots -/

private def rootStep (t r d : ℕ) : ℕ := if (r + d) * (r + d) ≤ t then r + d else r

private def powers : ℕ → List ℕ
  | 0 => []
  | n + 1 => 2 ^ n :: powers n

private theorem foldl_rootStep (t : ℕ) : ∀ n r : ℕ, r * r ≤ t → t < (r + 2 ^ n) * (r + 2 ^ n) →
    (powers n).foldl (rootStep t) r = Nat.sqrt t := by
  intro n
  induction n with
  | zero => exact fun r h h' => Nat.eq_sqrt.mpr ⟨h, by simpa [powers] using h'⟩
  | succ n ih =>
    intro r h h'
    rw [powers, List.foldl_cons, rootStep]
    split
    · refine ih _ (by assumption) ?_
      rwa [Nat.add_assoc, ← Nat.two_mul, ← pow_succ']
    · exact ih _ h (by omega)

private theorem powers_eq (w : List Bool) :
    (w.zipIdx.map fun y => 2 ^ (w.drop (y.2 + 1)).length) = powers w.length := by
  have key : ∀ (w : List Bool) (n m : ℕ), n = m + w.length →
      ((w.zipIdx m).map fun y => 2 ^ (n - (y.2 + 1))) = powers w.length := by
    intro w
    induction w with
    | nil => intros; rfl
    | cons b w ih =>
      intro n m h
      rw [List.length_cons] at h ⊢
      rw [List.zipIdx_cons, List.map_cons, ih n (m + 1) (by omega), powers]
      simp only [show n - (m + 1) = w.length by omega]
  simpa using key w w.length 0 (by simp)

private theorem length_encode (n : ℕ) : (bitEncode n).length = n.size :=
  MetaMathlibExt.BinaryNatEncoding.length_encodeNat n

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := (Nat.lt_size_self a).trans_le
    (Nat.pow_le_pow_right two_pos (Nat.le_add_right a.size b.size))
  have hb := (Nat.lt_size_self b).trans_le
    (Nat.pow_le_pow_right two_pos (Nat.le_add_left b.size a.size))
  omega

private theorem polyTwoPow {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] {l : α → List β} (hl : PolyRaw l) :
    PolyRaw fun a => 2 ^ (l a).length := by
  have key : ∀ (l : List β) (c : ℕ), l.foldl (fun c _ => c + c) c = c * 2 ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => intro c; rw [List.foldl_cons, ih, List.length_cons, pow_succ]; ring
  refine (PolyRaw.foldlLinear (f := fun _ c _ => c + c) hl (.const 1)
    ((PolyRaw.fst.comp .snd).natAdd (PolyRaw.fst.comp .snd)) 1 fun _ c d => ?_).congr
      fun a => by simp [key]
  have : (c + c).size ≤ c.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self c
    omega
  rw [length_encode, length_encode]
  omega

private theorem polySqrt : PolyRaw Nat.sqrt := by
  have hb : PolyRaw fun t : ℕ => (bitEncode t : List Bool) := .of_nat PHCollapse.polyEncode
  have hp : PolyRaw fun t : ℕ => powers (bitEncode t).length :=
    (PolyRaw.listMapIdx (f := fun t y => 2 ^ ((bitEncode t).drop (y.2 + 1)).length) hb
      (polyTwoPow ((PolyRaw.fst.comp hb).drop_comp ((PolyRaw.snd.comp .snd).comp .succ)))).congr
        fun t => powers_eq _
  have hs : PolyRaw fun p : (ℕ × ℕ) × ℕ => p.1.2 + p.2 := (PolyRaw.fst.comp .snd).natAdd .snd
  have ht : PolyRaw fun p : (ℕ × ℕ) × ℕ => p.1.1 := PolyRaw.fst.comp .fst
  refine (PolyRaw.foldlLinear (f := rootStep) hp (.const 0) (((ht.decide_lt (hs.natMul hs)).ite
    (PolyRaw.fst.comp .snd) hs).congr fun p => ?_) 1 fun t r d => ?_).congr fun t => ?_
  · by_cases h : (p.1.2 + p.2) * (p.1.2 + p.2) ≤ p.1.1 <;> simp [rootStep, h]
  · have := size_add_le r d
    rw [length_encode, length_encode, length_encode, rootStep]
    split <;> omega
  · refine foldl_rootStep t _ 0 (Nat.zero_le _) ?_
    rw [length_encode, Nat.zero_add]
    exact (Nat.lt_size_self t).trans_le (Nat.le_mul_of_pos_left _ (by positivity))

/-! ### The scan -/

-- The state is the number of formulas still to be read, the number of tokens read before this
-- number became zero, and whether every token was expected and valid.
private def scanStep (s : ℕ × (ℕ × Bool)) (t : ℕ) : ℕ × (ℕ × Bool) :=
  if s.1 = 0 then (0, (s.2.1, false)) else (s.1 - 1 + arity t, (s.2.1 + 1, s.2.2 && isToken t))

private def scanTokens (l : List ℕ) : ℕ × (ℕ × Bool) := l.foldl scanStep (1, (0, true))

private theorem foldl_scanStep : ∀ (l : List ℕ) (k p : ℕ) (b : Bool),
    (l.foldl scanStep (k, (p, b))).2.1 = p + readLen k l ∧
      (decide ((l.foldl scanStep (k, (p, b))).1 = 0) && (l.foldl scanStep (k, (p, b))).2.2) =
        (b && isFormulas k l) := by
  intro l
  induction l with
  | nil => intro k p b; cases k <;> simp [readLen, isFormulas, Bool.and_comm]
  | cons t l ih =>
    rintro (_ | k) p b
    · obtain ⟨h₁, h₂⟩ := ih 0 p false
      rw [List.foldl_cons, show scanStep (0, (p, b)) t = (0, (p, false)) from rfl, h₁, h₂]
      simp [readLen, isFormulas]
    · obtain ⟨h₁, h₂⟩ := ih (k + arity t) (p + 1) (b && isToken t)
      rw [List.foldl_cons, show scanStep (k + 1, (p, b)) t =
        (k + arity t, (p + 1, b && isToken t)) from rfl, h₁, h₂]
      simp only [readLen, isFormulas, Bool.and_assoc, and_true]
      omega

private theorem polyArity : PolyRaw arity := by
  have h (n : ℕ) : PolyRaw fun t : ℕ => decide (t = n) := PolyRaw.decide_eq .id (.const n)
  exact ((h 12).ite (.const 2) ((h 30).ite (.const 2) ((h 6).ite (.const 1) ((h 20).ite (.const 1)
    (.const 0))))).congr fun t => by simp [arity]

private theorem polyIsToken : PolyRaw isToken :=
  (PolyRaw.decide_mem .id (.const _)).or_comp ((polySqrt.natMul polySqrt).decide_eq .id)

private theorem polyScan : PolyRaw scanTokens := by
  have hs : PolyRaw fun p : (List ℕ × (ℕ × (ℕ × Bool))) × ℕ => p.1.2 := PolyRaw.fst.comp .snd
  have ht : PolyRaw fun p : (List ℕ × (ℕ × (ℕ × Bool))) × ℕ => p.2 := .snd
  refine PolyRaw.foldlLinear (f := fun _ => scanStep) .id (.const _)
    (((hs.comp .fst).decide_eq (.const 0)).ite
    ((PolyRaw.const 0).pair (((hs.comp .snd).comp .fst).pair (.const false)))
    ((((hs.comp .fst).natSub (.const 1)).natAdd (ht.comp polyArity)).pair
      ((((hs.comp .snd).comp .fst).comp .succ).pair (((hs.comp .snd).comp .snd).and_comp
        (ht.comp polyIsToken)))) |>.congr fun p => by simp [scanStep]) 8 fun _ s t => ?_
  obtain ⟨k, p, b⟩ := s
  have h₁ := size_add_le k 1
  have h₂ := size_add_le p 1
  rw [Nat.size_one] at h₁ h₂
  have h₃ : k ≠ 0 → (k - 1 + arity t).size ≤ (k + 1).size := fun hk => by
    apply Nat.size_le_size
    have : arity t ≤ 2 := by unfold arity; split_ifs <;> omega
    omega
  unfold scanStep
  split <;> simp only [PolyRaw.encode_pair, PolyRaw.encode_bool, List.length_append,
    length_delimit, length_encode, List.length_singleton, Nat.size_zero]
  · omega
  · have := h₃ (by assumption)
    omega

/-! ### Results of the scan -/

/-- **Length of the first formula of a list.** A list of natural numbers is read from left to right
with a counter which starts at $1$. Each number read lowers the counter by $1$ and then raises it by
$2$ if it is $12$ or $30$ (conjunction and until), by $1$ if it is $6$ or $20$ (negation and next),
and by $0$ otherwise. The value is how many numbers are read until the counter is $0$, or the length
of the list if this never happens. -/
public def firstLength (l : List ℕ) : ℕ := (scanTokens l).2.1

/-- **Test for token lists.** The Boolean test which is true on a list of natural numbers if and
only if the list is the token list of an LTL formula with atoms in $\mathbb{N}$. -/
public def isFormula (l : List ℕ) : Bool := decide ((scanTokens l).1 = 0) && (scanTokens l).2.2

/-- **The first formula of a list has the length of its token list.** For every LTL formula
$\varphi$ with atoms in $\mathbb{N}$ and every list $r$ of natural numbers, the length of the first
formula of the list formed by the tokens of $\varphi$ followed by $r$ is the number of tokens of
$\varphi$. -/
public theorem firstLength_tokens (φ : Formula ℕ) (rest : List ℕ) :
    firstLength (φ.tokens ++ rest) = φ.tokens.length := by
  rw [firstLength, scanTokens, (foldl_scanStep _ 1 0 true).1, readLen_tokens]
  simp [readLen]

/-- **The test for token lists is correct.** For every list $l$ of natural numbers, the test for
token lists is true on $l$ if and only if $l$ is the token list of an LTL formula with atoms in
$\mathbb{N}$. -/
public theorem isFormula_iff (l : List ℕ) :
    isFormula l = true ↔ ∃ φ : Formula ℕ, φ.tokens = l := by
  rw [isFormula, scanTokens, (foldl_scanStep _ 1 0 true).2, Bool.true_and, isFormulas_iff]
  constructor
  · rintro ⟨φs, h, rfl⟩
    obtain ⟨φ, rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨φ, by simp⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨[φ], rfl, by simp⟩

/-- **Rejected lists do not decode.** If the test for token lists is false on a list $l$ of natural
numbers, then decoding $l$ to an LTL formula fails. -/
public theorem decodeList_eq_none {l : List ℕ} (h : ¬ isFormula l = true) :
    Formula.decodeList l = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact fun φ hφ => h ((isFormula_iff l).mpr ⟨φ, Formula.decodeList_eq_some_iff.mp hφ⟩)

/-- **The length of the first formula is raw polynomial-time.** The map sending a list of natural
numbers to the length of its first formula is raw polynomial-time. -/
public theorem polyFirstLength : PolyRaw firstLength := (polyScan.comp .snd).comp .fst

/-- **The test for token lists is raw polynomial-time.** The test on lists of natural numbers which
is true exactly on the token lists of LTL formulas is raw polynomial-time. -/
public theorem polyIsFormula : PolyRaw isFormula :=
  ((polyScan.comp .fst).decide_eq (.const 0)).and_comp ((polyScan.comp .snd).comp .snd)

end MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
