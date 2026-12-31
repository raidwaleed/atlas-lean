/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import PhyslibExt.Elasticity.BoltTrial

/-!
# Load sharing in the closed-joint trial

The bolt and the clamped members take complementary fractions of the applied load.

## i. Overview

The two parallel springs share a displacement in the trial. The trial reduction in
compression can exceed the preload; it is not the actual reduction after contact loss.

## ii. Key results

* `SpringTrial.stiffnessFraction_bounds` bounds the bolt's share strictly between zero and one.
* `SpringTrial.trial_load_sharing` gives both trial increments, including at zero load.

## iii. Table of contents

* A. Stiffness fraction and trial increments

## iv. References

The force balance and displacement use `BoltTrial.rules` in `PhyslibExt.Elasticity.BoltTrial`.
-/

namespace SpringTrial

/-! ## A. Stiffness fraction and trial increments -/

/-- **Bounds on the bolt stiffness fraction.** For positive real axial stiffnesses `b` of the
bolt and `m` of the clamped members, the fraction `b / (b + m)` is strictly between zero and one.

Source: Derived here. The fraction convention is from [J. A. Chambers, *Preloaded Joint
Analysis Methodology for Space Flight Systems* (NASA TM 106943, 1995, p. 11,
(29)–(30))][chambers1995preloaded] (not read; unverified). -/
public lemma stiffnessFraction_bounds {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    0 < b / (b + m) ∧ b / (b + m) < 1 :=
  ⟨div_pos hb (add_pos hb hm), (div_lt_one₀ (add_pos hb hm)).mpr (lt_add_of_pos_right b hm)⟩

/-- The algebraic split holds for any real load when the combined stiffness is nonzero. -/
private lemma shares_of_displacement {b m P x : ℝ} (hd : b + m ≠ 0) (hx : x = P / (b + m)) :
    let C := b / (b + m)
    b * x = C * P ∧ m * x = (1 - C) * P ∧ (P = 0 → b * x = 0 ∧ m * x = 0) := by
  have share (k : ℝ) : k * x = k / (b + m) * P := by
    rw [hx, ← mul_div_assoc, div_mul_eq_mul_div₀]
  refine ⟨share b, ?_, ?_⟩
  · rw [one_sub_div hd, add_sub_cancel_left]
    exact share m
  · intro hP
    simp [hx, hP]

/-- **Bolt tension increase and clamping force loss in the closed-joint trial.** Let the real
bolt and member stiffnesses `b, m` and preload `F` be positive. Apply a tensile load `P ≥ 0`
at the outer faces with no temperature change. For any real `x` satisfying `b*x + m*x = P`,
put `C = b / (b + m)`. The bolt tension increases by `b*x = C*P` and member compression falls
by `m*x = (1-C)*P`. Both changes vanish at zero load. Even if `m*x > F`, the formulas describe
the signed trial, not the actual forces after separation. The preload and load sign conditions
belong to the model in `BoltTrial.rules`; the algebraic split needs neither.

Source: Derived here. For the closed-joint conventions see [J. A. Chambers, *Preloaded Joint
Analysis Methodology for Space Flight Systems* (NASA TM 106943, 1995, p. 9, Fig. 5(b), p. 10,
(19), and p. 11, (29)–(30))][chambers1995preloaded] (not read; unverified).

Source: For displacement and bolt load see [J. K. Ramsey, *Mechanics of Preloaded Bolt Tensile
Loading With Focus on Load Introduction Factor* (NASA/TM-20250005284, 2025, corrected August
2026, p. 10, (14)–(15), and p. 13, (23)–(25))][ramsey2025mechanics] (not read; unverified). -/
public lemma trial_load_sharing {b m F P x : ℝ} (hb : 0 < b) (hm : 0 < m) (hF : 0 < F)
    (hP : 0 ≤ P) (h : b * x + m * x = P) :
    let C := b / (b + m)
    b * x = C * P ∧ m * x = (1 - C) * P ∧ (P = 0 → b * x = 0 ∧ m * x = 0) :=
  shares_of_displacement (add_pos hb hm).ne' (((BoltTrial.rules b m F P hb hm hF hP).2.1 x).mp h)

end SpringTrial
