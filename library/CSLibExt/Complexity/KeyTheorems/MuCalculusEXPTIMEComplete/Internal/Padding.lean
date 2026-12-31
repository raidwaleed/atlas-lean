/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Padding
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.UniformRefuters.Internal.Compile
import CSLibExt.Computability.Complexity.UniformRefuters.Internal.Pipe

/-!
# Exponential time by polynomial reductions and by padding

The class `EXP` is closed under polynomial-time many-one reductions (`mem_EXP_of_polyManyOneRed`),
and a problem is in `EXP` if it is decided in polynomial time on words that are padded to a length
that is exponential in a polynomial (`mem_EXP_of_polyPadded`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Turing

private theorem indicator_langOf (L : DecisionProblem) (x : List Bool) :
    Turing.MultiTapeTM.indicator (langOf L) x = L x := by
  by_cases h : L x = true <;> simp [Turing.MultiTapeTM.indicator, langOf, h]

/-- A polynomial is at most a power of the variable plus a constant. -/
private theorem exists_eval_le (p : Polynomial ℕ) : ∃ d K : ℕ, ∀ n, p.eval n ≤ n ^ d + K := by
  obtain ⟨c, d, -, h⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow p
  refine ⟨2 * d, (2 * c + 2) ^ d, fun n => (h n).trans ?_⟩
  rcases lt_or_ge n (c + 2) with hn | hn
  · exact (Nat.pow_le_pow_left (by omega) d).trans (Nat.le_add_left _ _)
  · refine le_trans ?_ (Nat.le_add_right _ _)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) d

/-- The elementary exponential estimate follows `UniformRefuters.Internal.BruteForce`, where it is
private. -/
private theorem add_mul_two_pow_le (a b c : ℕ) : a + c * 2 ^ b ≤ 2 ^ (a + c + b) := by
  have ha : a < 2 ^ a := Nat.lt_two_pow_self
  have hc : c < 2 ^ c := Nat.lt_two_pow_self
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h₁ : (a + 1) * (c + 1) ≤ 2 ^ a * 2 ^ c := Nat.mul_le_mul ha hc
  rw [pow_add, pow_add]
  calc a + c * 2 ^ b ≤ (a + 1) * (c + 1) * 2 ^ b := by nlinarith [Nat.zero_le (a * c * 2 ^ b)]
    _ ≤ 2 ^ a * 2 ^ c * 2 ^ b := Nat.mul_le_mul_right _ h₁

/-- `EXP` is closed under polynomial-time many-one reductions: if a decision problem has a
polynomial-time many-one reduction to a problem in `EXP`, then it is in `EXP`. -/
private theorem mem_EXP_of_polyManyOneRed {L L' : DecisionProblem}
    (h : Cslib.Complexity.PolyManyOneRed L L') (hL' : L' ∈ EXP) : L ∈ EXP := by
  obtain ⟨f, hf, hfL⟩ := h
  obtain ⟨d, hd⟩ := hL'
  obtain ⟨c₁, c₂, k, S, _, M, hdec, htime, -⟩ := Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mp hd
  obtain ⟨k', N, F, q, hF⟩ := Cslib.UniformRefutersWanted.Internal.exists_machine_of_isPolyTime hf
  obtain ⟨k'', S', hS', G, hG⟩ := Cslib.UniformRefutersWanted.Internal.exists_pipe F M
  obtain ⟨e, K, he⟩ := exists_eval_le (2 * q + q + .C c₂ + 6 + .C c₁ + q ^ d)
  have hG (x : List Bool) := hG x (f x) _ _ _ (hF x).1 (hF x).2.1 (hdec (f x)) (htime (f x))
  have ht : Cslib.Turing.MultiTapeTM.TimeBoundedBy G fun n => 2 ^ K * 2 ^ (n ^ e) + 0 := by
    intro x
    refine (hG x).2.mono ?_
    have h₁ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (hF x).2.2 d)
    have h₂ := Nat.mul_le_mul_left c₁ h₁
    have h₃ := add_mul_two_pow_le (2 * q.eval x.length + q.eval x.length + c₂ + 6)
      (q.eval x.length ^ d) c₁
    have h₄ := he x.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_ofNat] at h₄
    have h₅ := Nat.pow_le_pow_right two_pos h₄
    have h₆ := (hF x).2.2
    beta_reduce
    rw [Nat.add_zero, ← pow_add, Nat.add_comm K]
    omega
  refine ⟨e, Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mpr
    ⟨_, 0, k'', S', hS', G, fun x => ?_, ht, _, ht.spaceBoundedBy⟩⟩
  have := (hG x).1
  rwa [indicator_langOf, ← hfL, ← indicator_langOf L] at this

-- `EXP` by polynomial padding. A problem is in `EXP` if a polynomial-time test decides every word
-- `x` from its delimited form followed by any number `m ≥ 2 ^ p (|x|)` of padding symbols, for some
-- polynomial `p`.
theorem mem_EXP_of_polyPadded {L : DecisionProblem} {V : List Bool → Bool} (hV : IsPolyTime V)
    (p : Polynomial ℕ) (h : ∀ (x : List Bool) (m : ℕ), 2 ^ p.eval x.length ≤ m →
      V (delimit x ++ List.replicate m false) = L x) : L ∈ EXP := by
  -- The problem for words `delimit x ++ y` with a block `y` that makes them longer than `p (|x|)`.
  let L' : DecisionProblem := fun z =>
    decide (p.eval (firstFrame z).length ≤ z.length) && L (firstFrame z)
  let V' : List Bool → Bool := fun t =>
    decide (p.eval (firstFrame (firstFrame t)).length ≤ (firstFrame t).length) &&
      V (delimit (firstFrame (firstFrame t)) ++ afterFrame t)
  have hF : PolyRaw fun t : List Bool => firstFrame t := .of_bits polyFirstFrame
  have hF' : PolyRaw fun t : List Bool => firstFrame (firstFrame t) := hF.comp hF
  have hV' : IsPolyTime V' := by
    have h₁ : PolyRaw fun t : List Bool =>
        V (delimit (firstFrame (firstFrame t)) ++ afterFrame t) :=
      .of_bits ((polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame).comp hV)
    exact (PolyRaw.and_comp (.le (.polyEval p (.length_comp hF')) (.length_comp hF)) h₁).isPolyTime
  have hL' : L' ∈ EXP := by
    refine SuccinctCircuitValueEXPComplete.Internal.mem_EXP_of_padded hV' fun z m hm => ?_
    simp only [V', L', firstFrame_delimit, afterFrame_delimit]
    by_cases hz : p.eval (firstFrame z).length ≤ z.length
    · rw [h _ _ ((Nat.pow_le_pow_right two_pos hz).trans hm)]
    · simp [hz]
  refine mem_EXP_of_polyManyOneRed
    ⟨fun x => delimit x ++ List.replicate (p.eval x.length) true, ?_, fun x => ?_⟩ hL'
  · exact polyPack polyId (polyReplicate p)
  · simp [L']

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
