/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iteration on separated scales

At each step the total mass contracts faster than the mass retained on the target set.
Stop at the first scale not exceeding the resolution. An upper bound on the number of
steps suffices to run the induction, so there is no rounding of logarithms.
-/

open Real

namespace FractalUncertainty

variable {α : Type*} {q a T β h : ℝ}

private lemma iterate_aux (ha : 0 < a) (hT : 1 < T) (hβ : 0 < β)
    (he : T ^ β * q = a) (hh : 0 < h) (Q : ℝ → α → Prop) (R M : α → ℝ)
    (hb : ∀ r x, Q r x → R x ≤ M x ∧ 0 ≤ M x)
    (hs : ∀ r : ℝ, h < r → r < 1 → ∀ x, Q r x →
      ∃ y, Q (r / T) y ∧ a * R x ≤ R y ∧ M y ≤ q * M x)
    (n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (hn : r / T ^ n ≤ h) (x : α) (hx : Q r x) :
    R x ≤ (h / r) ^ β * M x := by
  have hT0 := zero_lt_one.trans hT
  induction n generalizing r x with
  | zero =>
    simp only [pow_zero, div_one] at hn
    exact (hb r x hx).1.trans (le_mul_of_one_le_left (hb r x hx).2
      (one_le_rpow ((le_div_iff₀ hr).mpr (by simpa using hn)) hβ.le))
  | succ n ih =>
    by_cases hstop : r ≤ h
    · exact (hb r x hx).1.trans (le_mul_of_one_le_left (hb r x hx).2
        (one_le_rpow ((le_div_iff₀ hr).mpr (by simpa using hstop)) hβ.le))
    obtain ⟨y, hy, hR, hM⟩ := hs r (lt_of_not_ge hstop) hr' x hx
    have hrT : r / T < 1 := (div_lt_one hT0).mpr (hr'.trans hT)
    rw [pow_succ', ← div_div] at hn
    have hi := ih (div_pos hr hT0) hrT hn y hy
    apply le_of_mul_le_mul_left _ ha
    refine hR.trans (hi.trans ((mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq ?_))
    rw [show h / (r / T) = h / r * T by field_simp, mul_rpow (by positivity) hT0.le, ← he]
    ring

/-- For `0 < q < a` and `T > 1`, suppose every admissible state satisfies `R ≤ M` and
`M ≥ 0`. For `h > 0`, suppose each state at `h < r < 1` has a successor at `r/T` with
`R` at least `a` times and `M` at most `q` times their old values. Then every admissible
state at `1/2` satisfies `R ≤ (2h)^β M` for a common `β > 0`. -/
public theorem power_of_step (hq : 0 < q) (hqa : q < a) (hT : 1 < T) :
    ∃ β : ℝ, 0 < β ∧ ∀ h : ℝ, 0 < h → ∀ (Q : ℝ → α → Prop) (R M : α → ℝ),
      (∀ r x, Q r x → R x ≤ M x ∧ 0 ≤ M x) →
      (∀ r : ℝ, h < r → r < 1 → ∀ x, Q r x →
        ∃ y, Q (r / T) y ∧ a * R x ≤ R y ∧ M y ≤ q * M x) →
      ∀ x, Q (1 / 2) x → R x ≤ (2 * h) ^ β * M x := by
  have ha := hq.trans hqa
  have hT0 := zero_lt_one.trans hT
  let β := log (a / q) / log T
  have hβ : 0 < β := div_pos (log_pos ((one_lt_div hq).mpr hqa)) (log_pos hT)
  have he : T ^ β * q = a := by
    rw [rpow_def_of_pos hT0, show log T * β = log (a / q) from
      mul_div_cancel₀ _ (log_pos hT).ne', exp_log (div_pos ha hq), div_mul_cancel₀ _ hq.ne']
  refine ⟨β, hβ, ?_⟩
  intro h hh Q R M hb hs x hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * h by positivity)
    (inv_lt_one_of_one_lt₀ hT)
  have hn' : 1 / 2 / T ^ n ≤ h := by
    rw [inv_pow, ← one_div] at hn
    rw [div_right_comm, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [show 2 * h = h / (1 / 2) by ring]
  exact iterate_aux ha hT hβ he hh Q R M hb hs n (by norm_num) (by norm_num) hn' x hx

end FractalUncertainty
