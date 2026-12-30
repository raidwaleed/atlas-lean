/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.ArithmeticProofSystemsExistsPolyPcProofSizeLe

/-!
# Tests for the bound on $\mathbb P_c(\mathbb F)$ proof size in terms of endpoint size and lines

`exists_poly_pc_numLines_le` derives from
`Cslib.Logic.ArithmeticProofSystems.exists_poly_pc_proofSize_le` that the new proof also has at
most $q(s, k)$ lines, since each of its lines has size at least $2$. Over `ℚ`,
`timesZero_bound` gives one number that bounds the size of some proof of `x · 0 = 0` for every
two-line proof `viaA8 B` (A8 for `B`, then A8 for `x`) with `B · 0` a circuit, whatever the size
of `B`. Two examples check, for two concrete `B`, that `B · 0` is a circuit and that `viaA8 B`
has size 14, respectively 22, while the sides of its last line have 3 and 1 nodes. The last
example applies `exists_poly_pc_numLines_le` to the two-line
proof of `y + x = x + y` by A2 and R1.
-/

set_option autoImplicit false

namespace CSLibExtTest.Logic.ArithmeticProofSystemsExistsPolyPcProofSizeLe

open Cslib.Logic.ArithmeticProofSystems PreCircuit

/-! ## Few lines as well as small size -/

/-- Every pre-circuit has a node, its output node. -/
private theorem one_le_size {𝔽 V : Type*} (C : PreCircuit 𝔽 V) : 1 ≤ C.size := by
  unfold size
  obtain l | i := C.outputNode
  · have := l.isLt
    omega
  · have := i.isLt
    omega

/-- A proof has at most as many lines as its size. -/
private theorem numLines_le_proofSize {𝔽 V : Type*} (π : List (Equation 𝔽 V)) :
    numLines π ≤ proofSize π := by
  induction π with
  | nil => simp [numLines, proofSize]
  | cons e π ih =>
    have := one_le_size e.1
    simp only [numLines, proofSize, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The polynomial of `exists_poly_pc_proofSize_le` also bounds the number of lines of the new
proof. -/
private theorem exists_poly_pc_numLines_le (𝔽 : Type*) [Field 𝔽] (V : Type*) :
    ∃ q : MvPolynomial (Fin 2) ℕ, ∀ (s : ℕ) (F G : PreCircuit 𝔽 V), F.IsCircuit →
      G.IsCircuit → F.size ≤ s → G.size ≤ s →
      ∀ π : List (Equation 𝔽 V), IsPcProofOf π F G →
        ∃ π' : List (Equation 𝔽 V), IsPcProofOf π' F G ∧
          proofSize π' ≤ MvPolynomial.eval ![s, numLines π] q ∧
          numLines π' ≤ MvPolynomial.eval ![s, numLines π] q := by
  obtain ⟨q, hq⟩ := exists_poly_pc_proofSize_le 𝔽 V
  refine ⟨q, fun s F G hF hG hFs hGs π hπ => ?_⟩
  obtain ⟨π', hπ', h⟩ := hq s F G hF hG hFs hGs π hπ
  exact ⟨π', hπ', h, (numLines_le_proofSize π').trans h⟩

/-! ## A bound that does not see the intermediate circuits -/

/-- `x + y` over `ℚ`, built with `+`. -/
private def sumXY : PreCircuit ℚ (Fin 2) := leaf (.var 0) + leaf (.var 1)

/-- `y + x` over `ℚ`, built with `+`. -/
private def sumYX : PreCircuit ℚ (Fin 2) := leaf (.var 1) + leaf (.var 0)

/-- `x · 0` over `ℚ`. -/
private def timesZero : PreCircuit ℚ (Fin 2) := leaf (.var 0) * leaf (.const 0)

/-- `0` over `ℚ`. -/
private def zero : PreCircuit ℚ (Fin 2) := leaf (.const 0)

private theorem sumXY_isCircuit : sumXY.IsCircuit := ⟨by decide, by decide⟩

private theorem sumYX_isCircuit : sumYX.IsCircuit := ⟨by decide, by decide⟩

private theorem timesZero_isCircuit : timesZero.IsCircuit := ⟨by decide, by decide⟩

private theorem zero_isCircuit : zero.IsCircuit := ⟨by decide, by decide⟩

/-- `((x + y) · (x + y)) · 0` is a circuit. -/
private theorem square_times_zero_isCircuit : (sumXY * sumXY * zero).IsCircuit :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- `(((x + y) · (x + y)) · ((x + y) · (x + y))) · 0` is a circuit. -/
private theorem fourth_times_zero_isCircuit : (sumXY * sumXY * (sumXY * sumXY) * zero).IsCircuit :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- A8 for `B`, then A8 for `x`: a two-line proof of `x · 0 = 0` when `(B * zero).IsCircuit`. -/
private def viaA8 (B : PreCircuit ℚ (Fin 2)) : List (Equation ℚ (Fin 2)) :=
  [(B * zero, zero), (timesZero, zero)]

private theorem viaA8_isPcProofOf (B : PreCircuit ℚ (Fin 2)) (hB : (B * zero).IsCircuit) :
    IsPcProofOf (viaA8 B) timesZero zero := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · intro e he
    simp only [viaA8, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨hB, zero_isCircuit⟩
    · exact ⟨timesZero_isCircuit, zero_isCircuit⟩
  · intro earlier later e h
    rcases earlier with _ | ⟨a, _ | ⟨b, earlier⟩⟩
    · simp only [viaA8, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .inl (.a8 B)
    · simp only [viaA8, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact .inl (.a8 _)
    · simp only [viaA8, List.cons_append, List.cons.injEq] at h
      exact absurd h.2.2.symm (by simp)

/-- One number bounds the size of some proof of `x · 0 = 0` obtained from `viaA8 B`, for every
circuit `B · 0`, however large `B` is. -/
private theorem timesZero_bound : ∃ N : ℕ, ∀ B : PreCircuit ℚ (Fin 2), (B * zero).IsCircuit →
    ∃ π' : List (Equation ℚ (Fin 2)), IsPcProofOf π' timesZero zero ∧ proofSize π' ≤ N := by
  obtain ⟨q, hq⟩ := exists_poly_pc_proofSize_le ℚ (Fin 2)
  exact ⟨MvPolynomial.eval ![3, 2] q, fun B hB => hq 3 timesZero zero timesZero_isCircuit
    zero_isCircuit (by decide) (by decide) (viaA8 B) (viaA8_isPcProofOf B hB)⟩

/-- For `B = (x + y) · (x + y)` the proof `viaA8 B` is a proof of size 14, with circuits of up to
9 nodes, while the last line has circuits of at most 3 nodes. -/
example : (sumXY * sumXY * zero).IsCircuit ∧ proofSize (viaA8 (sumXY * sumXY)) = 14 ∧
    timesZero.size = 3 ∧ zero.size = 1 :=
  ⟨square_times_zero_isCircuit, rfl, rfl, rfl⟩

/-- For `B = ((x + y) · (x + y)) · ((x + y) · (x + y))` the proof `viaA8 B` has size 22. -/
example : (sumXY * sumXY * (sumXY * sumXY) * zero).IsCircuit ∧
    proofSize (viaA8 (sumXY * sumXY * (sumXY * sumXY))) = 22 :=
  ⟨fourth_times_zero_isCircuit, rfl⟩


/-! ## The two-line proof of `y + x = x + y` -/

/-- A2, then R1: a two-line $\mathbb P_c$ proof of `y + x = x + y`. -/
private theorem twoLine_isPcProofOf :
    IsPcProofOf [(sumXY, sumYX), (sumYX, sumXY)] sumYX sumXY := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨sumXY_isCircuit, sumYX_isCircuit⟩
    · exact ⟨sumYX_isCircuit, sumXY_isCircuit⟩
  · intro earlier later e h
    rcases earlier with _ | ⟨a, _ | ⟨b, earlier⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .inl (.a2 _ _)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact .inr (.inr (.r1 (List.mem_singleton.2 rfl)))
    · simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.2.2.symm (by simp)

/-- With `s = 3` and `k = 2`, a proof of `y + x = x + y` of size and number of lines at most
`q(3, 2)`. -/
example : ∃ q : MvPolynomial (Fin 2) ℕ, ∃ π' : List (Equation ℚ (Fin 2)),
    IsPcProofOf π' sumYX sumXY ∧ proofSize π' ≤ MvPolynomial.eval ![3, 2] q ∧
      numLines π' ≤ MvPolynomial.eval ![3, 2] q := by
  obtain ⟨q, hq⟩ := exists_poly_pc_numLines_le ℚ (Fin 2)
  exact ⟨q, hq 3 sumYX sumXY sumYX_isCircuit sumXY_isCircuit (by decide) (by decide)
    [(sumXY, sumYX), (sumYX, sumXY)] twoLine_isPcProofOf⟩

end CSLibExtTest.Logic.ArithmeticProofSystemsExistsPolyPcProofSizeLe
