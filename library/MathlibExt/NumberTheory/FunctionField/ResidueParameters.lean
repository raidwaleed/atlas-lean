/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Choosing the parameters in a multiplicity estimate

The coefficient block length is a fixed fraction of the field size, independent of the
number of units. The power block length is the integer square root of the field size.
-/

namespace MetaMathlibExt.PolynomialCharacter

private lemma block_length (b Q : ℕ) (h : 4 * (b + 1) ≤ Q) :
    ∃ A : ℕ, A ≤ Q ∧ b * (A + 1) < Q ∧ Q < 4 * (b + 1) * A := by
  let d := 2 * (b + 1)
  have hd : 0 < d := by unfold d; omega
  let A := Q / d
  have h1 : d * A ≤ Q := Nat.mul_div_le _ _
  have h2 : Q < d * (A + 1) := by
    have h3 := Nat.div_add_mod Q d
    have h4 := Nat.mod_lt Q hd
    rw [mul_add, mul_one]
    change Q < d * (Q / d) + d
    omega
  have hA : 2 ≤ A := (Nat.le_div_iff_mul_le hd).mpr (by unfold d; omega)
  refine ⟨A, Nat.div_le_self _ _, ?_, ?_⟩
  · have he := Nat.mul_le_mul_left b (show A + 1 ≤ 2 * A by omega)
    unfold d at h1
    rw [show 2 * (b + 1) * A = b * (2 * A) + 2 * A by ring] at h1
    omega
  · rw [show 4 * (b + 1) * A = d * (2 * A) by unfold d; ring]
    exact h2.trans_le (Nat.mul_le_mul_left _ (by omega))

private lemma dimension (r b c Q A B C M : ℕ) (hr : 0 < r) (hA : Q < 4 * (b + 1) * A)
    (hB : B * B ≤ Q) (hC : C = r * (1 + c * r) * (4 * (b + 1))) (hM : M + C = r * B) :
    M * (A + B + c * M) < B * r * A := by
  have hm : M ≤ r * B := by omega
  have hlt : M * (B + c * M) < C * A := by
    calc
      _ ≤ r * B * (B + c * (r * B)) := Nat.mul_le_mul hm (by gcongr)
      _ = r * (1 + c * r) * (B * B) := by ring
      _ < r * (1 + c * r) * (4 * (b + 1) * A) :=
        Nat.mul_lt_mul_of_pos_left (hB.trans_lt hA) (by positivity)
      _ = C * A := by rw [hC]; ring
  rw [add_assoc, mul_add]
  exact (Nat.add_lt_add_left hlt (M * A)).trans_eq (by rw [← add_mul, hM, mul_comm r])

private lemma estimate (r Q S B C M d : ℕ) (hr : 0 < r) (hB : 0 < B)
    (hq : Q ≤ 4 * B * B) (hm : M + C = r * B) (hh : r * B ≤ 2 * M)
    (hs : S * M ≤ Q * (B + d + 1)) :
    r * S ≤ Q + 8 * (C + r * (d + 1)) * B := by
  have hbr : B ≤ r * B := Nat.le_mul_of_pos_left B hr
  have hM : 0 < M := by omega
  have he : Q ≤ 8 * B * M := hq.trans (by
    calc
      _ ≤ 4 * B * (2 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring)
  apply Nat.le_of_mul_le_mul_right _ hM
  calc
    r * S * M = r * (S * M) := by ring
    _ ≤ r * (Q * (B + d + 1)) := Nat.mul_le_mul_left _ hs
    _ = Q * M + (C + r * (d + 1)) * Q := by
      rw [show r * (Q * (B + d + 1)) = Q * (r * B) + r * (d + 1) * Q by ring, ← hm]
      ring
    _ ≤ Q * M + (C + r * (d + 1)) * (8 * B * M) := Nat.add_le_add_left
      (Nat.mul_le_mul_left _ he) _
    _ = _ := by ring

/-- Suppose `S ≤ Q`, with `Q,r` positive. Assume `S*M ≤ Q*(B+d+1)` whenever
`A,M ≤ Q`, `b*(A+1)<Q`, and `M*(A+B+c*M)<B*r*A`. Then `r*S` is bounded by `Q`
plus a constant times `√Q`, uniformly in `Q` and `S`. -/
public theorem fiber_parameters (r b c d : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q S : ℕ, 0 < Q → S ≤ Q →
      (∀ A B M : ℕ, A ≤ Q → M ≤ Q → b * (A + 1) < Q →
        M * (A + B + c * M) < B * r * A → S * M ≤ Q * (B + d + 1)) →
      (r : ℝ) * S ≤ Q + C * Real.sqrt Q := by
  let C := r * (1 + c * r) * (4 * (b + 1))
  let T := 2 * C + r + 4 * (b + 1)
  let Z := 8 * (C + r * (d + 1)) + 4 * r * T
  refine ⟨Z, by positivity, fun Q S hq hs h => ?_⟩
  let B := Q.sqrt
  have hb : 0 < B := Nat.le_sqrt.mpr hq
  have hq' : Q ≤ 4 * B * B := by
    have hh : Q < (B + 1) * (B + 1) := Nat.lt_succ_sqrt Q
    exact hh.le.trans ((Nat.mul_le_mul (by omega : B + 1 ≤ 2 * B)
      (by omega : B + 1 ≤ 2 * B)).trans_eq (by ring))
  suffices hh : r * S ≤ Q + Z * B by
    exact (show (r : ℝ) * S ≤ Q + (Z : ℝ) * B by exact_mod_cast hh).trans
      (by gcongr; exact Real.nat_sqrt_le_real_sqrt)
  by_cases hT : T ≤ B
  · have hbb : B * B ≤ Q := Nat.sqrt_le Q
    have hbq : B ≤ Q := (Nat.le_mul_of_pos_left _ hb).trans hbb
    have hbr : B ≤ r * B := Nat.le_mul_of_pos_left B hr
    unfold T at hT
    obtain ⟨A, ha, hsmall, hlarge⟩ := block_length b Q (by omega)
    let M := r * B - C
    have hm : M + C = r * B := Nat.sub_add_cancel (by omega)
    have hmq : M ≤ Q := (Nat.sub_le _ _).trans ((Nat.mul_le_mul_right B
      (show r ≤ B by omega)).trans hbb)
    have hf := h A B M ha hmq hsmall (dimension r b c Q A B C M hr hlarge hbb rfl hm)
    exact (estimate r Q S B C M d hr hb hq' hm (by omega) hf).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right B (Nat.le_add_right _ _)) _)
  · calc
      _ ≤ r * (4 * B * B) := Nat.mul_le_mul_left _ (hs.trans hq')
      _ ≤ r * (4 * T * B) := by gcongr; omega
      _ = 4 * r * T * B := by ring
      _ ≤ Q + Z * B := (Nat.mul_le_mul_right B (Nat.le_add_left _ _)).trans
        (Nat.le_add_left _ _)

end MetaMathlibExt.PolynomialCharacter
