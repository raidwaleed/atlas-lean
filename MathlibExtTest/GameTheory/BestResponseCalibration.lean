/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BestResponseCalibration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.GameTheory.BestResponseCalibration`

Covers `swapRegret_bestResponse_le_two_mul_calibrationError` with a concrete positive nonzero
instance and a genuine negative boundary test dropping only the utility bound `hu`.
-/

namespace MathlibExtTest.GameTheory.BestResponseCalibration

open scoped BigOperators Classical
open MathlibExt.GameTheory.Regret

/-- Positive nonzero test: $T = 2$ rounds with forecasts $p = (1/4, 3/4)$ and outcomes
$y = (\mathrm{true}, \mathrm{false})$ under indicator utility $u(a, b) = \mathbf{1}_{a = b}$.
The theorem bounds swap regret (which equals $2 > 0$) by twice the $\ell_1$ calibration error
($3$). -/
example :
    let y : Fin 2 → Bool := fun t => if t = 0 then true else false
    let p : Fin 2 → ℝ := fun t => if t = 0 then 1 / 4 else 3 / 4
    let u : Bool → Bool → ℝ := fun a b => if a = b then 1 else 0
    let best : ℝ → Bool := fun v => decide (1 / 2 ≤ v)
    swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) ≤
      2 * ∑ v ∈ Finset.univ.image p,
        |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| := by
  intro y p u best
  refine swapRegret_bestResponse_le_two_mul_calibrationError y p u best ?_ ?_ ?_
  · intro t
    fin_cases t <;> simp [p] <;> norm_num
  · intro a b
    cases a <;> cases b <;> simp [u]
  · intro v hv a
    rcases Finset.mem_image.mp hv with ⟨t, -, rfl⟩
    fin_cases t <;> cases a <;> simp [p, u, best] <;> norm_num

/-- Genuine negative boundary test: dropping only `hu : ∀ a b, u a b ∈ Set.Icc 0 1`
(rescaling utilities to $[0, 3]$ on $T = 1$, $p_0 = 1/2$, $y_0 = \mathrm{true}$) gives
`swapRegret = 3 > 1 = 2 * |1 - 1/2|`. -/
example :
    let y : Fin 1 → Bool := fun _ => true
    let p : Fin 1 → ℝ := fun _ => 1 / 2
    let u : Bool → Bool → ℝ := fun a b => if a = b then 3 else 0
    let best : ℝ → Bool := fun _ => false
    (∀ t, p t ∈ Set.Icc 0 1) ∧
    (∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false) ∧
    ¬ (swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) ≤
      2 * ∑ v ∈ Finset.univ.image p,
        |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)|) := by
  intro y p u best
  refine ⟨fun _ => by simp [p]; norm_num, ?_, ?_⟩
  · intro v hv a
    rcases Finset.mem_image.mp hv with ⟨t, -, rfl⟩
    cases a
    · simp [p, u, best]
    · simp [p, u, best]; norm_num
  · have hrhs :
        2 * ∑ v ∈ Finset.univ.image p,
          |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
            v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| = 1 := by
      have himg : Finset.univ.image p = {(1 / 2 : ℝ)} := by
        ext v; simp [p]
      rw [himg, Finset.sum_singleton]
      have h1 : (Finset.univ.filter fun t : Fin 1 => p t = 1 / 2 ∧ y t = true) = Finset.univ := by
        ext t; simp [p, y]
      have h2 : (Finset.univ.filter fun t : Fin 1 => p t = 1 / 2) = Finset.univ := by
        ext t; simp [p]
      rw [h1, h2]
      norm_num
    have hlhs :
        3 ≤ swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) := by
      simp only [swapRegret, expectedLoss]
      have hinf :
          Finset.univ.inf' Finset.univ_nonempty
              (fun δ : Bool → Bool =>
                ∑ t : Fin 1, ∑ a : Bool,
                  (Pi.single (best (p t)) (1 : ℝ) : Bool → ℝ) a * (1 - u (δ a) (y t))) ≤
            ∑ t : Fin 1, ∑ a : Bool,
              (Pi.single (best (p t)) (1 : ℝ) : Bool → ℝ) a * (1 - u true (y t)) :=
        Finset.inf'_le (f := fun δ : Bool → Bool =>
          ∑ t : Fin 1, ∑ a : Bool,
            (Pi.single (best (p t)) (1 : ℝ) : Bool → ℝ) a * (1 - u (δ a) (y t)))
          (Finset.mem_univ (fun _ => true))
      have hval1 :
          ∑ t : Fin 1, ∑ a : Bool,
            (Pi.single (best (p t)) (1 : ℝ) : Bool → ℝ) a * (1 - u a (y t)) = 1 := by
        simp [best, u, y]
      have hval2 :
          ∑ t : Fin 1, ∑ a : Bool,
            (Pi.single (best (p t)) (1 : ℝ) : Bool → ℝ) a * (1 - u true (y t)) = -2 := by
        simp [best, u, y]
        norm_num
      linarith
    linarith

end MathlibExtTest.GameTheory.BestResponseCalibration
