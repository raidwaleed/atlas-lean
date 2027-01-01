/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FermatCheck

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

open FermatCheck

private def cubeTests := [31, 7, 97, 307, 79]

private theorem cube_eleven : ∀ t : Fin 256, 2 ≤ t.val →
    check 11 3 1 t.val cubeTests && check 11 3 11 t.val cubeTests := by decide +kernel

private theorem cube_seventeen : ∀ t : Fin 256, 2 ≤ t.val →
    check 17 3 1 t.val cubeTests && check 17 3 17 t.val cubeTests := by decide +kernel

private theorem cube_twenty_three : ∀ t : Fin 2662, 2 ≤ t.val →
    check 23 3 1 t.val cubeTests && check 23 3 23 t.val cubeTests := by
  have hc : ∀ a : Fin 22, ∀ b : Fin 121, 2 ≤ a.val * 121 + b.val →
      check 23 3 1 (a.val * 121 + b.val) cubeTests &&
        check 23 3 23 (a.val * 121 + b.val) cubeTests := by decide +kernel
  intro t ht
  let a : Fin 22 := ⟨t.val / 121, (Nat.div_lt_iff_lt_mul (by decide : 0 < 121)).mpr t.isLt⟩
  let b : Fin 121 := ⟨t.val % 121, Nat.mod_lt _ (by decide)⟩
  have he : a.val * 121 + b.val = t.val := by
    simpa only [a, b, Nat.mul_comm] using Nat.div_add_mod t.val 121
  have ht' : 2 ≤ a.val * 121 + b.val := he.symm ▸ ht
  simpa only [he] using hc a b ht'

public theorem small_cube_check {X W c r : ℕ} (hx : 2 ≤ X) (hr : r = 11 ∨ r = 17 ∨ r = 23)
    (hc : c = 1 ∨ c = r) (he : (X ^ r - 1) / (X - 1) = c * W ^ 3) :
    256 ≤ X ∧ (r = 23 → 2662 ≤ X) := by
  have ht : ∀ t ∈ cubeTests, Nat.Prime t ∧ 3 ∣ t - 1 := by
    simp only [cubeTests, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl | rfl) <;> norm_num
  have h := not_checked (by omega) cubeTests ht he
  have hex : ¬(check r 3 1 X cubeTests && check r 3 r X cubeTests) = true := by
    rw [Bool.and_eq_true]
    rcases hc with rfl | rfl
    · exact fun e => h e.1
    · exact fun e => h e.2
  rcases hr with rfl | rfl | rfl
  · have := le_of_not_gt fun hlt => hex (cube_eleven ⟨X, hlt⟩ hx)
    omega
  · have := le_of_not_gt fun hlt => hex (cube_seventeen ⟨X, hlt⟩ hx)
    omega
  · have := le_of_not_gt fun hlt => hex (cube_twenty_three ⟨X, hlt⟩ hx)
    omega

public theorem small_equal_check {X W r l : ℕ} (hx : 2 ≤ X)
    (hr : (r = 11 ∧ l = 5) ∨ (r = 23 ∧ l = 11))
    (he : (X ^ r - 1) / (X - 1) = W ^ l) : 244 ≤ X := by
  by_contra! hlt
  have h := not_checked (by decide : 0 < 1) (X := X) (r := r) (W := W) (l := l)
  rw [← one_mul (W ^ l)] at he
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have htab : ∀ t : Fin 244, 2 ≤ t.val → check 11 5 1 t.val [401, 431, 211] := by decide +kernel
    apply h [401, 431, 211] _ he (htab ⟨X, hlt⟩ hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl) <;> norm_num
  · have htab : ∀ t : Fin 244, 2 ≤ t.val → check 23 11 1 t.val [419, 331, 67] := by decide +kernel
    apply h [419, 331, 67] _ he (htab ⟨X, hlt⟩ hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl) <;> norm_num

end MetaMathlibExt.NagellLjunggrenStructure.Internal
