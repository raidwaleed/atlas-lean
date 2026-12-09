/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.FeedbackCapabilityComplete

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set MeasureTheory
open MathlibExt.Analysis.Control.FeedbackCapabilityWanted

/-! ### Positive nonzero test for `exists_feedback_bddAbove_of_lt` -/

private def closedLoop (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ)
    (f : ℝ → ℝ) (w : ℕ → ℝ) (y₀ : ℝ) : (t : ℕ) → Fin (t + 1) → ℝ
  | 0 => fun _ => y₀
  | t + 1 =>
    let prev := closedLoop h f w y₀ t
    Fin.snoc prev (f (prev (Fin.last t)) + h t prev + w (t + 1))

private lemma exists_closedLoop (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ)
    (f : ℝ → ℝ) (w : ℕ → ℝ) (y₀ : ℝ) :
    ∃ y u : ℕ → ℝ, y 0 = y₀ ∧ (∀ t, u t = h t (fun i => y i)) ∧
      (∀ t, y (t + 1) = f (y t) + u t + w (t + 1)) := by
  have hprefix : ∀ m n (hmn : m ≤ n) (i : Fin (m + 1)),
      closedLoop h f w y₀ n ⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2) hmn)⟩ =
        closedLoop h f w y₀ m i := by
    intro m n hmn i
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      have h1 : closedLoop h f w y₀ (n + 1) ⟨i.1, by omega⟩ =
          closedLoop h f w y₀ n ⟨i.1, by omega⟩ := by
        have hk : (⟨i.1, by omega⟩ : Fin (n + 2)) = (⟨i.1, by omega⟩ : Fin (n + 1)).castSucc := rfl
        rw [hk]
        simp only [closedLoop, Fin.snoc_castSucc]
      exact h1.trans ih
  let y : ℕ → ℝ := fun t => closedLoop h f w y₀ t (Fin.last t)
  have hloop_eq : ∀ n (i : Fin (n + 1)), closedLoop h f w y₀ n i = y i.1 := fun n i =>
    (hprefix i.1 n (Nat.le_of_lt_succ i.2) (Fin.last i.1)).symm ▸ rfl
  refine ⟨y, fun t => h t (fun i => y i), rfl, fun _ => rfl, fun t => ?_⟩
  have hfun : (fun i : Fin (t + 1) => y i.1) = closedLoop h f w y₀ t := by
    ext i; exact (hloop_eq t i).symm
  show closedLoop h f w y₀ (t + 1) (Fin.last (t + 1)) =
    f (y t) + h t (fun i => y i.1) + w (t + 1)
  rw [hfun]
  simp only [closedLoop, Fin.snoc_last, y]

example :
    ∃ h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ, (∀ t, NullMeasurable (h t) volume) ∧
      ∃ y u : ℕ → ℝ, y 0 = 3 ∧ (∀ t, u t = h t (fun i => y i)) ∧
        (∀ t, y (t + 1) = 2 * y t + u t + 1) ∧
        BddAbove (range fun t => |y t| + |u t|) := by
  have hL : (2 : ℝ) < 3 / 2 + √2 := by
    have : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  obtain ⟨h, hh, hstab⟩ := exists_feedback_bddAbove_of_lt 2 hL
  obtain ⟨y, u, hy0, hu, hdyn⟩ := exists_closedLoop h (fun x => 2 * x) (fun _ => 1) 3
  refine ⟨h, hh, y, u, hy0, hu, hdyn, ?_⟩
  refine hstab 1 zero_lt_one (fun x => 2 * x) ?_ (fun _ => 1) (fun _ => by norm_num) y u hu hdyn
  intro L' hL'
  refine ⟨0, fun x x' => ?_⟩
  rw [add_zero, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (le_of_lt hL') (abs_nonneg _)

/-! ### Positive nonzero test for `exists_unbounded_of_le` -/

example :
    let h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ := fun t v => -v (Fin.last t)
    ∃ f : ℝ → ℝ, (∀ L' > (3 : ℝ), ∃ a : ℝ, ∀ x x', |f x - f x'| ≤ L' * (|x - x'| + a)) ∧
      ∃ w : ℕ → ℝ, (∀ t, |w t| ≤ 1) ∧
      ∃ y u : ℕ → ℝ, y 0 = 5 ∧ (∀ t, u t = h t (fun i => y i)) ∧
        (∀ t, y (t + 1) = f (y t) + u t + w (t + 1)) ∧
        ¬ BddAbove (range fun t => |y t|) := by
  have hL : 3 / 2 + √2 ≤ (3 : ℝ) := by
    have : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  exact exists_unbounded_of_le 3 hL 1 zero_lt_one
    (fun t v => -v (Fin.last t))
    (fun t => (measurable_pi_apply (Fin.last t)).neg.nullMeasurable) 5

/-! ### Negative boundary test: `exists_feedback_bddAbove_of_lt` fails at `L = 3/2 + √2` -/

example :
    ¬ ∃ h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ, (∀ t, NullMeasurable (h t) volume) ∧
      ∀ W : ℝ, 0 < W →
      ∀ f : ℝ → ℝ,
        (∀ L' > 3 / 2 + √2, ∃ a : ℝ, ∀ x x', |f x - f x'| ≤ L' * (|x - x'| + a)) →
      ∀ w : ℕ → ℝ, (∀ t, |w t| ≤ W) →
      ∀ y u : ℕ → ℝ, (∀ t, u t = h t (fun i => y i)) →
        (∀ t, y (t + 1) = f (y t) + u t + w (t + 1)) →
        BddAbove (range fun t => |y t| + |u t|) := by
  rintro ⟨h, hh, hstab⟩
  obtain ⟨f, hf, w, hw, y, u, _, hu, hdyn, hunbdd⟩ :=
    exists_unbounded_of_le (3 / 2 + √2) le_rfl 1 zero_lt_one h hh 0
  obtain ⟨M, hM⟩ := hstab 1 zero_lt_one f hf w hw y u hu hdyn
  apply hunbdd
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : |y t| + |u t| ≤ M := hM ⟨t, rfl⟩
  linarith [abs_nonneg (u t)]
