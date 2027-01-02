/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CryptarithmDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CRYPTARITHM belongs to NP
-/

-- The certificate lists one digit for each position of `letters i`. A letter stands for the digit
-- listed at its first position. The check asks that the instance is well formed, that every letter
-- stands for a digit below the base, that different letters stand for different digits, and that
-- the values of the three words satisfy the sum. The values are computed in binary by Horner's
-- rule. For a well-formed instance with a solution `f`, the certificate that lists `f` along
-- `letters i` passes the check, and its encoding has at most `n²` bits, where `n` is the length of
-- the canonical encoding of the instance.

namespace MetaMathlibExt.Complexity.NPComplete.Cryptarithm

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The digit that the certificate `ds` gives the letter `a`: the entry of `ds` at the first
position of `a` in `letters i`, or `0` when `ds` has no such entry. -/
private def digit (i : CryptarithmInstance) (ds : List ℕ) (a : ℕ) : ℕ :=
  ds.getD ((letters i).idxOf a) 0

/-- The check of a certificate `ds` against an instance `i`: `i` is well formed, and `digit i ds`
sends the letters of `i` to digits below the base, is injective on them and makes the sum
correct. -/
private def check (i : CryptarithmInstance) (ds : List ℕ) : Bool :=
  decide (2 ≤ i.1) && !decide (i.2.1 = []) && !decide (i.2.2.1 = []) && !decide (i.2.2.2 = []) &&
    decide ((letters i).dedup.length ≤ i.1) &&
    (letters i).all (fun a => decide (digit i ds a < i.1)) &&
    (letters i).all (fun a => (letters i).all fun c =>
      !decide (digit i ds a = digit i ds c) || decide (a = c)) &&
    decide (wordValue i.1 (digit i ds) i.2.1 + wordValue i.1 (digit i ds) i.2.2.1 =
      wordValue i.1 (digit i ds) i.2.2.2)

private theorem check_iff {i : CryptarithmInstance} {ds : List ℕ} :
    check i ds = true ↔ WellFormed i ∧ (∀ a ∈ letters i, digit i ds a < i.1) ∧
      Set.InjOn (digit i ds) {a | a ∈ letters i} ∧
      wordValue i.1 (digit i ds) i.2.1 + wordValue i.1 (digit i ds) i.2.2.1 =
        wordValue i.1 (digit i ds) i.2.2.2 := by
  simp [check, WellFormed, Set.InjOn, and_assoc, imp_iff_not_or]

/-! ### Polynomial time -/

-- Horner's rule in base `b` over the digits `ds`, starting from `v`, gives a number of at most
-- `size v + m (size b + 1)` bits, where `m` is the length of the canonical encoding of `ds`. The
-- digits may exceed the base.
private theorem size_horner (b : ℕ) (ds : List ℕ) (v : ℕ) :
    (ds.foldl (fun v d => d + b * v) v).size ≤ v.size + (bitEncode ds).length * (b.size + 1) := by
  induction ds generalizing v with
  | nil => simp
  | cons d ds ih =>
    have h₁ := ih (d + b * v)
    have h₂ := PolyRaw.length_encode_add_le d (b * v)
    have h₃ := size_mul_le b v
    simp only [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode] at h₁ h₂ ⊢
    nlinarith

-- If the base `b a`, the digit `f a x` and the word `w a` are raw polynomial-time maps of `a`,
-- `(a, x)` and `a`, then so is the map sending `a` to the value of `w a` in base `b a` when each
-- letter `x` stands for `f a x`. The digits may exceed the base.
private theorem polyWordValue {α : Type} [BitstringEncoding α] {b : α → ℕ} {f : α → ℕ → ℕ}
    {w : α → List ℕ} (hb : PolyRaw b) (hf : PolyRaw fun p : α × ℕ => f p.1 p.2)
    (hw : PolyRaw w) : PolyRaw fun a => wordValue (b a) (f a) (w a) := by
  have h : PolyRaw fun p : ℕ × List ℕ => p.2.foldl (fun v d => d + p.1 * v) 0 := by
    refine PolyRaw.foldl_ctx (f := fun q : (ℕ × List ℕ) × ℕ × ℕ => q.2.2 + q.1.1 * q.2.1)
      (PolyRaw.const 0) PolyRaw.snd (by fun_prop) (Polynomial.X ^ 2) fun p j => ?_
    have h₁ := size_horner p.1 (p.2.take j) 0
    have h₂ := PolyRaw.length_encode_take p.2 j
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, Nat.size_zero,
      Polynomial.eval_pow, Polynomial.eval_X] at h₁ h₂ ⊢
    nlinarith
  refine (hb.pair (hw.listMap hf)).comp h |>.congr fun a => ?_
  rw [wordValue, List.map_reverse, Nat.ofDigits_eq_foldr, List.foldr_reverse]
  rfl

attribute [local fun_prop] PolyRaw.le polyWordValue

private theorem polyCheck : PolyRaw fun p : CryptarithmInstance × List ℕ => check p.1 p.2 := by
  unfold check digit letters
  fun_prop

/-! ### The certificate of a solution -/

private theorem digit_map {i : CryptarithmInstance} (f : ℕ → ℕ) {a : ℕ} (ha : a ∈ letters i) :
    digit i ((letters i).map f) a = f a := by
  have h := List.idxOf_lt_length_iff.mpr ha
  rw [digit, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_idxOf]

private theorem check_map {i : CryptarithmInstance} (hw : WellFormed i) {f : ℕ → ℕ}
    (hd : ∀ a ∈ letters i, f a < i.1) (hi : Set.InjOn f {a | a ∈ letters i})
    (he : wordValue i.1 f i.2.1 + wordValue i.1 f i.2.2.1 = wordValue i.1 f i.2.2.2) :
    check i ((letters i).map f) = true := by
  have hv : ∀ w ⊆ letters i, wordValue i.1 (digit i ((letters i).map f)) w = wordValue i.1 f w :=
    fun w hs => congrArg _ (List.map_congr_left fun a ha => digit_map f (hs (by simpa using ha)))
  refine check_iff.mpr ⟨hw, fun a ha => digit_map f ha ▸ hd a ha,
    hi.congr fun a ha => (digit_map f ha).symm, ?_⟩
  rwa [hv _ (by simp [letters]), hv _ (by simp [letters]), hv _ (by simp [letters])]

private theorem length_map_le {i : CryptarithmInstance} {f : ℕ → ℕ}
    (hd : ∀ a ∈ letters i, f a < i.1) :
    (bitEncode ((letters i).map f)).length ≤ (bitEncode i).length ^ 2 := by
  have h := PolyRaw.length_encode_list_le ((letters i).map f) (bitEncode i.1).length
    (by simpa using fun a ha => PolyRaw.length_encode_nat_mono (hd a ha).le)
  have hx := PolyRaw.length_le_encode_list i.2.1
  have hy := PolyRaw.length_le_encode_list i.2.2.1
  have hz := PolyRaw.length_le_encode_list i.2.2.2
  rw [List.length_map, letters, List.length_append, List.length_append] at h
  rw [sq]
  refine h.trans (Nat.mul_le_mul ?_ ?_) <;> simp only [PolyRaw.length_encode_prod] <;> omega

/-- **CRYPTARITHM belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem cryptarithm_mem_NP : cryptarithmDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CryptarithmFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc (polyCanonical_prod hc hc)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd (polyDecodable_prod hd hd)))
    hc hd (fun x => ?_) polyCheck (fun i ds h => ?_) (Polynomial.X ^ 2) ?_
  · cases hx : bitDecode (α := CryptarithmInstance) x <;> simp [cryptarithmDec, hx]
  · exact (check_iff.mp h).imp_right fun h => ⟨digit i ds, h⟩
  · rintro i ⟨hw, f, hf, hi, he⟩
    exact ⟨_, check_map hw hf hi he, by simpa using length_map_le hf⟩

end MetaMathlibExt.Complexity.NPComplete.Cryptarithm
