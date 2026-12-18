/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Numerical.Binary32AddNormal

/-!
# Tests for `Float32.Model.toRat?_add`
-/

namespace Float32.Model.Test

open Cslib.Algorithms.Lean.FloatingPoint (fl)
open Float.Model (Format UnpackedFloat)

/-- Positive test: adding two nonzero normal `Float32.Model` values (`1.5 + (-1.25)`) in the
normal range produces `some (fl 24 (3 / 2 + (-5 / 4)))`. -/
example :
    let a : Float32.Model := Float32.Model.pack (.finite .positive (3 * 2 ^ 22) (-23) (by decide))
    let b : Float32.Model := Float32.Model.pack (.finite .negative (5 * 2 ^ 21) (-23) (by decide))
    a.toRat? = some (3 / 2 : ℚ) ∧
    b.toRat? = some (-5 / 4 : ℚ) ∧
    (Float32.Model.add a b).toRat? = some (fl 24 ((3 / 2 : ℚ) + (-5 / 4 : ℚ))) := by
  intro a b
  have ha : a.toRat? = some (3 / 2 : ℚ) := by
    have hexp : UnpackedFloat.unpackExponent (spec := Format.binary32) a.toBits.toBitVec =
        127#8 := by decide
    have hmant : UnpackedFloat.unpackMantissa (spec := Format.binary32) a.toBits.toBitVec =
        0x400000#23 := by decide
    have hsign : UnpackedFloat.unpackSign (spec := Format.binary32) a.toBits.toBitVec =
        0#1 := by decide
    rw [Float32.Model.toRat?_eq]
    simp only [Float32.Model.unpack, UnpackedFloat.unpack, hexp, hmant, hsign,
      show (127#8 = -1#8) ↔ False by decide, show (127#8 = 0#8) ↔ False by decide, ite_false]
    norm_num [UnpackedFloat.Sign.ofBitVec, UnpackedFloat.Sign.apply,
      Format.exponentBias, Format.mantissaBits]
  have hb : b.toRat? = some (-5 / 4 : ℚ) := by
    have hexp : UnpackedFloat.unpackExponent (spec := Format.binary32) b.toBits.toBitVec =
        127#8 := by decide
    have hmant : UnpackedFloat.unpackMantissa (spec := Format.binary32) b.toBits.toBitVec =
        0x200000#23 := by decide
    have hsign : UnpackedFloat.unpackSign (spec := Format.binary32) b.toBits.toBitVec =
        1#1 := by decide
    rw [Float32.Model.toRat?_eq]
    simp only [Float32.Model.unpack, UnpackedFloat.unpack, hexp, hmant, hsign,
      show (127#8 = -1#8) ↔ False by decide, show (127#8 = 0#8) ↔ False by decide, ite_false]
    norm_num [UnpackedFloat.Sign.ofBitVec, UnpackedFloat.Sign.apply,
      Format.exponentBias, Format.mantissaBits]
  refine ⟨ha, hb, ?_⟩
  exact Float32.Model.toRat?_add a b (3 / 2) (-5 / 4) ha hb (by norm_num) (by norm_num)

/-- Negative boundary test: when `|x + y|` exceeds `(2 ^ 24 - 1) * 2 ^ 104` (here
`2 ^ 127 + 2 ^ 127 = 2 ^ 128`), `Float32.Model.add` overflows to `+∞` so `toRat?` is `none`,
showing `hhi` cannot be dropped. -/
example :
    let a : Float32.Model := Float32.Model.pack (.finite .positive (2 ^ 23) 104 (by decide))
    ∃ x y : ℚ,
      a.toRat? = some x ∧
      a.toRat? = some y ∧
      (2 : ℚ) ^ (-126 : ℤ) ≤ |x + y| ∧
      ¬ (|x + y| ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) ∧
      (Float32.Model.add a a).toRat? ≠ some (fl 24 (x + y)) := by
  intro a
  have ha : a.toRat? = some ((2 : ℚ) ^ (127 : ℤ)) := by
    have hexp : UnpackedFloat.unpackExponent (spec := Format.binary32) a.toBits.toBitVec =
        254#8 := by decide
    have hmant : UnpackedFloat.unpackMantissa (spec := Format.binary32) a.toBits.toBitVec =
        0#23 := by decide
    have hsign : UnpackedFloat.unpackSign (spec := Format.binary32) a.toBits.toBitVec =
        0#1 := by decide
    rw [Float32.Model.toRat?_eq]
    simp only [Float32.Model.unpack, UnpackedFloat.unpack, hexp, hmant, hsign]
    split_ifs with h1 h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · norm_num [UnpackedFloat.Sign.ofBitVec, UnpackedFloat.Sign.apply,
        Format.exponentBias, Format.mantissaBits]
  have hnone : (Float32.Model.add a a).toRat? = none := by
    have hexp : UnpackedFloat.unpackExponent (spec := Format.binary32)
        (Float32.Model.add a a).toBits.toBitVec = 255#8 := by decide
    have hmant : UnpackedFloat.unpackMantissa (spec := Format.binary32)
        (Float32.Model.add a a).toBits.toBitVec = 0#23 := by decide
    rw [Float32.Model.toRat?_eq]
    simp only [Float32.Model.unpack, UnpackedFloat.unpack, hexp, hmant]
    split_ifs with h1 h2
    · rfl
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
  refine ⟨(2 : ℚ) ^ (127 : ℤ), (2 : ℚ) ^ (127 : ℤ), ha, ha,
    by norm_num, by norm_num, ?_⟩
  rw [hnone]
  simp

end Float32.Model.Test
