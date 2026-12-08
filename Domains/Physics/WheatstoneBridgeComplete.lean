/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.LinearMNAStamping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Wheatstone bridge with an oriented open-circuit reading -/

namespace WantedExt.Physics

open PhyslibExt.Circuits.LinearMNAStamping

/-- An unloaded Wheatstone bridge with positive ohmic resistances `A`, `B`, `C`, `D`
and an ideal DC source of arbitrary real voltage `E` has leg currents `E / (A + B)`
and `E / (C + D)`. Its midpoint potentials are the drops across the bottom arms,
`E * B / (A + B)` and `E * D / (C + D)`, so the left-minus-right reading is
`E * (B / (A + B) - D / (C + D))`. Reversing the ordered detector terminals
negates the reading. Four equal arms give two midpoint potentials `E / 2` and zero output.

Nodes `0`, `1`, `2`, `3` are ground, top rail, left midpoint, right midpoint.
Branches `0`, `1`, `2`, `3` are respectively the arms `A`, `B`, `C`, `D`, oriented
from top to midpoint and midpoint to ground; branch `4` is the ideal voltage source,
oriented from top to ground. The branch-equation hypothesis uses constant DC data,
zero external nodal injections and no capacitor or inductor branches. There is no
detector branch, hence no detector current coupling the legs; a loaded detector is
outside this model. `Vout p n` is the potential at the first terminal minus that
at the second.

Sources: Bryan Lizon and Joseph Wu, *A Basic Guide to Bridge Measurements*,
rev. A (March 2024), §1, figures 1-2 and 1-3,
https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf;
Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning*
(Analog Devices, 1999), §2, figure 2.3;
Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8, *Bridge Circuits*,
https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/bridge-circuits/. -/
public theorem wheatstoneBridge_outputVoltage
    (E A B C D : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (v : Fin 4 → ℝ) (vb i : Fin 5 → ℝ)
    (hbridge : satisfiesBranchEquations
      (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])
      {0, 1, 2, 3} ∅ ∅ {4} ![A, B, C, D, 0] 0 0 ![0, 0, 0, 0, E]
      0 0 (fun _ => v) (fun _ => vb) (fun _ => i)) :
    let Vout : Fin 4 → Fin 4 → ℝ := fun p n => v p - v n
    v 1 = E ∧
      (i 0 = E / (A + B) ∧ i 1 = E / (A + B)) ∧
      (i 2 = E / (C + D) ∧ i 3 = E / (C + D)) ∧
      (v 2 = B * i 1 ∧ v 3 = D * i 3) ∧
      (v 2 = E * B / (A + B) ∧ v 3 = E * D / (C + D)) ∧
      Vout 2 3 = E * (B / (A + B) - D / (C + D)) ∧
      Vout 3 2 = -Vout 2 3 ∧
      (A = B ∧ A = C ∧ A = D → v 2 = E / 2 ∧ v 3 = E / 2 ∧ Vout 2 3 = 0) := by
  dsimp only
  rcases hbridge with ⟨hgnd, hvb, hkcl, hR, -, -, hS⟩
  have hv0 : v 0 = 0 := hgnd 0
  have hvb0 := congrFun (hvb 0) 0
  have hvb1 := congrFun (hvb 0) 1
  have hvb2 := congrFun (hvb 0) 2
  have hvb3 := congrFun (hvb 0) 3
  have hvb4 := congrFun (hvb 0) 4
  have hkcl2 := congrFun (hkcl 0) 2
  have hkcl3 := congrFun (hkcl 0) 3
  simp only [physicalIncidence, MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.neg_apply,
    Fin.sum_univ_four, Fin.sum_univ_five, Pi.zero_apply] at hvb0 hvb1 hvb2 hvb3 hvb4 hkcl2 hkcl3
  norm_num at hvb0 hvb1 hvb2 hvb3 hvb4 hkcl2 hkcl3
  have hR0 : vb 0 = A * i 0 := by simpa using hR 0 0 (by simp)
  have hR1 : vb 1 = B * i 1 := by simpa using hR 0 1 (by simp)
  have hR2 : vb 2 = C * i 2 := by simpa using hR 0 2 (by simp)
  have hR3 : vb 3 = D * i 3 := by simpa using hR 0 3 (by simp)
  have hS4 : vb 4 = E := by simpa using hS 0 4 (by simp)
  have hv1 : v 1 = E := by linarith
  have hi01 : i 0 = i 1 := by linarith
  have hi23 : i 2 = i 3 := by linarith
  have hAB : A + B ≠ 0 := by linarith
  have hCD : C + D ≠ 0 := by linarith
  have hi0 : i 0 = E / (A + B) := by
    rw [eq_div_iff hAB]
    rw [← hi01] at hR1
    linarith
  have hi1 : i 1 = E / (A + B) := hi01.symm.trans hi0
  have hi2 : i 2 = E / (C + D) := by
    rw [eq_div_iff hCD]
    rw [← hi23] at hR3
    linarith
  have hi3 : i 3 = E / (C + D) := hi23.symm.trans hi2
  have hv2_i : v 2 = B * i 1 := by linarith
  have hv3_i : v 3 = D * i 3 := by linarith
  have hv2 : v 2 = E * B / (A + B) := by
    rw [hv2_i, hi1]
    ring
  have hv3 : v 3 = E * D / (C + D) := by
    rw [hv3_i, hi3]
    ring
  have hvout : v 2 - v 3 = E * (B / (A + B) - D / (C + D)) := by
    rw [hv2, hv3]
    ring
  refine ⟨hv1, ⟨hi0, hi1⟩, ⟨hi2, hi3⟩, ⟨hv2_i, hv3_i⟩, ⟨hv2, hv3⟩, hvout, by ring, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  have hA2 : A + A ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hv2]; field_simp [hA.ne']; ring
  · rw [hv3]; field_simp [hA.ne']; ring
  · rw [hvout]; ring

end WantedExt.Physics
