/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMECompleteDefs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Padding
import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Parsing
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Satisfiability of the modal μ-calculus is in EXP

The tokens of a closed formula give a table of its nodes. The formula is satisfiable if and only if
there is a closed set of codes of labels containing a code with node `0` live. Each live diamond has
a successor in the set respecting the boxes. Elimination runs in polynomial time in the encoded
table and padding, with `2 ^ poly(input bit length)` padding bits sufficient, so satisfiability is
in `EXP` (`muCalculusSatDec_mem_EXP`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Modal.MuCalculus
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-- The table of the nodes of the closed formula that a word encodes, or the empty table if the word
encodes none. -/
private def tableOf (x : List Bool) : List (ℕ × ℕ) :=
  (bitDecode (α := List ℕ) x).elim [] fun ts => if isClosedFormula ts then table ts else []

private theorem polyRaw_tableOf : PolyRaw tableOf :=
  .of_bits (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) (.ite polyRaw_isClosedFormula polyRaw_table .nil) [])

/-- With enough padding, a word encodes a satisfiable closed formula if and only if its table is not
empty and a code remains after elimination. -/
private theorem muCalculusSatDec_eq {x pad : List Bool}
    (hpad : 2 ^ (width x.length * (x.length * (x.length + 1))) ≤ pad.length) :
    muCalculusSatDec x = (decide (0 < (tableOf x).length) && survives (tableOf x) pad) := by
  rw [muCalculusSatDec]
  cases hx : bitDecode (α := List ℕ) x with
  | none => rw [show tableOf x = [] by rw [tableOf, hx, Option.elim_none]]; rfl
  | some ts =>
    have ht : tableOf x = if isClosedFormula ts then table ts else [] := by
      rw [tableOf, hx, Option.elim_some]
    dsimp only
    by_cases h : isClosedFormula ts = true
    · obtain ⟨φ, hφ, hcl⟩ := isClosedFormula_iff.mp h
      have hocc := occ_table hφ
      have hlen : (table ts).length ≤ x.length := length_table.trans_le (decoded_list_length_le hx)
      have hs := survives_iff hocc hcl (le_trans (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul (width_mono hlen) (Nat.mul_le_mul hlen (Nat.succ_le_succ hlen)))) hpad)
      rw [ite_eq_left h] at ht
      rw [ht, hφ, decide_eq_true hocc.lt, Bool.true_and]
      by_cases hsat : muSat φ
      · simp [hcl, hsat, hs.mpr hsat]
      · simp [hsat, Bool.eq_false_iff.mpr (mt hs.mp hsat)]
    · rw [ite_eq_right h] at ht
      rw [ht]
      cases hφ : muDecodeList ts with
      | none => rfl
      | some φ =>
        have hcl : ¬ φ.Closed := fun hcl => h (isClosedFormula_iff.mpr ⟨φ, hφ, hcl⟩)
        simp [hcl]

-- Satisfiability of the modal μ-calculus is in `EXP`.
theorem muCalculusSatDec_mem_EXP : muCalculusSatDec ∈ EXP := by
  obtain ⟨p, hp⟩ := exists_width_eval
  have ht : PolyRaw fun z : List Bool => tableOf (firstFrame z) :=
    .comp (.of_bits polyFirstFrame) polyRaw_tableOf
  have hs : PolyRaw fun z : List Bool => survives (tableOf (firstFrame z)) (afterFrame z) :=
    .comp (.pair ht (.of_bits polyAfterFrame)) polyRaw_survives
  refine mem_EXP_of_polyPadded (V := fun z => decide (0 < (tableOf (firstFrame z)).length) &&
    survives (tableOf (firstFrame z)) (afterFrame z)) (PolyRaw.isPolyTime (by fun_prop))
      (p * (.X * (.X + 1))) fun x m hm => ?_
  simp only [firstFrame_delimit, afterFrame_delimit]
  exact (muCalculusSatDec_eq (by simpa [hp] using hm)).symm

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
