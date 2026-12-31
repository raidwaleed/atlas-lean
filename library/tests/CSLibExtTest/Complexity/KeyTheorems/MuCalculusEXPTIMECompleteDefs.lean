/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMECompleteDefs

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete

open Cslib.Modal Cslib.Modal.MuCalculus MetaMathlibExt.BitstringEncoding

example : ¬ muSat .bot := fun ⟨_, _, _, h⟩ => h

example : ¬ muSat (.and (.atom 0) (.natom 0)) := fun ⟨_, _, _, h⟩ => h.2 h.1

/-- A model with one world, which sees itself if `r` holds. -/
private def oneWorld (r : Prop) : KripkeModel Unit ℕ := ⟨⟨()⟩, fun _ _ => r, fun _ _ => True⟩

/-- The greatest fixed point of `◇ X`: an infinite path starts here. -/
private def infinite : MuFormula ℕ := .nu (.dia (.var 0))

/-- The least fixed point of `□ X`: every path from here is finite. -/
private def finite : MuFormula ℕ := .mu (.box (.var 0))

private theorem muSat_infinite : muSat infinite :=
  ⟨Unit, oneWorld True, (), fun _ => True, fun _ _ => ⟨(), trivial, trivial⟩, trivial⟩

private theorem muSat_finite : muSat finite :=
  ⟨Unit, oneWorld False, (), fun _ h => h _ fun _ hr => hr.elim⟩

/-- The least fixed point of `X` is empty. -/
example : ¬ muSat (.mu (.var 0)) := fun ⟨_, _, _, h⟩ => h (fun _ => False) fun _ h => h

/-- No world starts an infinite path if all its paths are finite. -/
private theorem not_muSat_and : ¬ muSat (.and infinite finite) := by
  rintro ⟨W, M, w, ⟨T, hT, hw⟩, h⟩
  refine h (fun v => ¬ T v) (fun v hv hTv => ?_) hw
  obtain ⟨u, hu, hTu⟩ := hT v hTv
  exact hv u hu hTu

private theorem dec_eq_true_iff (φ : MuFormula ℕ) :
    muCalculusSatDec (bitEncode (muTokens φ)) = true ↔ φ.Closed ∧ muSat φ := by
  simp [muCalculusSatDec, muDecodeList_muTokens]

example : muCalculusSatDec (bitEncode (muTokens infinite)) = true :=
  (dec_eq_true_iff _).mpr ⟨Nat.one_pos, muSat_infinite⟩

example : muCalculusSatDec (bitEncode (muTokens finite)) = true :=
  (dec_eq_true_iff _).mpr ⟨Nat.one_pos, muSat_finite⟩

example : muCalculusSatDec (bitEncode (muTokens (.and infinite finite))) = false := by
  rw [← Bool.not_eq_true, dec_eq_true_iff]
  exact fun h => not_muSat_and h.2

/-- A formula with a free variable is rejected. -/
example : muCalculusSatDec (bitEncode (muTokens (.or .top (.var 0)))) = false := by
  rw [← Bool.not_eq_true, dec_eq_true_iff]
  exact fun h => Nat.not_lt_zero _ h.1.2

/-- Tokens after the end of the formula are rejected. -/
example : muCalculusSatDec (bitEncode (muTokens .top ++ muTokens .top)) = false := by
  have : muDecodeList (muTokens .top ++ muTokens .top) = none := by
    simp [muDecodeList, muParseFuel, muTokens]
  simp [muCalculusSatDec, this]

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete
