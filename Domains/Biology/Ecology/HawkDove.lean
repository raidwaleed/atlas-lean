/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorStability
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Hawk–Dove game: the unique evolutionarily stable strategy

In the Hawk–Dove game with resource value `V > 0` and injury cost `C > 0`, the row-player payoff
matrix (with rows and columns ordered Hawk `0`, Dove `1`) is `!![(V - C) / 2, V; 0, V / 2]`. A
mixed strategy is `![p, 1 - p]` (`0 ≤ p ≤ 1`). Maynard Smith (1982, Ch. 2) showed that when
`V < C` the unique ESS plays Hawk with probability `V / C`, while when `C ≤ V` pure Hawk (`p = 1`)
is the unique ESS.

## Main definitions

* `payoffMatrix V C`: the 2×2 Hawk–Dove payoff matrix `!![(V - C) / 2, V; 0, V / 2]`.

## Main results

* `isESS_iff_of_lt`: for `0 < V` and `V < C`, `IsESS (payoffMatrix V C) ![p, 1 - p] ↔ p = V / C`.
* `isESS_iff_of_le`: for `0 < C` and `C ≤ V`, `IsESS (payoffMatrix V C) ![p, 1 - p] ↔ p = 1`.

## References

* J. Maynard Smith, *Evolution and the Theory of Games*, Cambridge Univ. Press (1982), Ch. 2.
* J. Maynard Smith and G. R. Price, *The logic of animal conflict*, Nature **246** (1973), 15–18.
  https://doi.org/10.1038/246015a0
-/

@[expose] public section

namespace Domains.Biology.Ecology.HawkDove

open Matrix
open MathlibExt.Biology.Dynamics.Replicator (IsESS)

/-- **Hawk–Dove payoff matrix.** The row player's payoffs `!![(V - C) / 2, V; 0, V / 2]` for
resource value `V` and injury cost `C`, ordered Hawk (index `0`), Dove (index `1`). -/
noncomputable def payoffMatrix (V C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(V - C) / 2, V; 0, V / 2]

private lemma vec_eq_pair {q : Fin 2 → ℝ} (hsum : ∑ i, q i = 1) :
    q = ![q 0, 1 - q 0] := by
  ext i
  fin_cases i
  · rfl
  · simp only [Fin.sum_univ_two] at hsum
    change q 1 = 1 - q 0
    linarith

private lemma isMixed_pair_iff (p : ℝ) :
    ((∀ i : Fin 2, 0 ≤ (![p, 1 - p] : Fin 2 → ℝ) i) ∧ ∑ i : Fin 2, (![p, 1 - p] : Fin 2 → ℝ) i = 1)
      ↔ 0 ≤ p ∧ p ≤ 1 := by
  constructor
  · rintro ⟨hnn, _⟩
    have h0 := hnn 0
    have h1 := hnn 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simpa using h0
      · simp; linarith
    · simp [Fin.sum_univ_two]

private lemma payoff_sub_payoff (V C r s t : ℝ) :
    (![r, 1 - r] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![t, 1 - t]) -
        (![s, 1 - s] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![t, 1 - t]) =
      (r - s) * (V - t * C) / 2 := by
  simp only [payoffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma pair_ne_iff (r s : ℝ) :
    (![r, 1 - r] : Fin 2 → ℝ) ≠ ![s, 1 - s] ↔ r ≠ s := by
  constructor
  · intro hne hrs
    exact hne (by rw [hrs])
  · intro hrs heq
    have h0 := congr_fun heq 0
    simp only [Matrix.cons_val_zero] at h0
    exact hrs h0

/-- **Hawk–Dove with costly fights** (Maynard Smith 1982, Ch. 2): for `0 < V` and `V < C`, the
strategy `![p, 1 - p]` is an evolutionarily stable state of `payoffMatrix V C`
(`IsESS (payoffMatrix V C) ![p, 1 - p]`) if and only if `p = V / C`.

Source: Maynard Smith (1982), Ch. 2. -/
theorem isESS_iff_of_lt (V C : ℝ) (hV : 0 < V) (hVC : V < C) (p : ℝ) :
    IsESS (payoffMatrix V C) ![p, 1 - p] ↔ p = V / C := by
  have hC : 0 < C := lt_trans hV hVC
  constructor
  · intro hESS
    obtain ⟨hp0, hp1⟩ := (isMixed_pair_iff p).mp hESS.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpC : p * C < V := (lt_div_iff₀ hC).mp hlt
      have hp_lt_one : p < 1 := lt_trans hlt ((div_lt_one hC).mpr hVC)
      have h1mix : (∀ i : Fin 2, 0 ≤ (![1, 1 - 1] : Fin 2 → ℝ) i) ∧
          ∑ i : Fin 2, (![1, 1 - 1] : Fin 2 → ℝ) i = 1 :=
        (isMixed_pair_iff 1).mpr ⟨by norm_num, le_rfl⟩
      have hnash : (0 : ℝ) ≥ (![1, 1 - 1] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![p, 1 - p]) -
          (![p, 1 - p] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![p, 1 - p]) :=
        sub_nonpos.mpr (hESS.isNash.2 ![1, 1 - 1] h1mix)
      rw [payoff_sub_payoff] at hnash
      have hpos : 0 < (1 - p) * (V - p * C) / 2 := by
        have h1 : 0 < 1 - p := by linarith
        have h2 : 0 < V - p * C := by linarith
        positivity
      linarith
    · have hpC : V < p * C := (div_lt_iff₀ hC).mp hgt
      have hp_pos : 0 < p := lt_trans (div_pos hV hC) hgt
      have h0mix : (∀ i : Fin 2, 0 ≤ (![0, 1 - 0] : Fin 2 → ℝ) i) ∧
          ∑ i : Fin 2, (![0, 1 - 0] : Fin 2 → ℝ) i = 1 :=
        (isMixed_pair_iff 0).mpr ⟨le_rfl, by norm_num⟩
      have hnash : (0 : ℝ) ≥ (![0, 1 - 0] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![p, 1 - p]) -
          (![p, 1 - p] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![p, 1 - p]) :=
        sub_nonpos.mpr (hESS.isNash.2 ![0, 1 - 0] h0mix)
      rw [payoff_sub_payoff] at hnash
      have hpos : 0 < (0 - p) * (V - p * C) / 2 := by
        have h1 : 0 < p * (p * C - V) / 2 := by
          have : 0 < p * C - V := by linarith
          positivity
        linarith
      linarith
  · intro hp
    subst hp
    refine ⟨(isMixed_pair_iff (V / C)).mpr ⟨(div_pos hV hC).le, (div_le_one hC).mpr hVC.le⟩, ?_⟩
    intro q hq hqne
    have hq_eq : q = ![q 0, 1 - q 0] := vec_eq_pair hq.2
    rw [hq_eq] at hqne ⊢
    have hq0_ne : q 0 ≠ V / C := (pair_ne_iff (q 0) (V / C)).mp hqne
    have heq_pay : (![q 0, 1 - q 0] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![V / C, 1 - V / C]) =
        (![V / C, 1 - V / C] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![V / C, 1 - V / C]) := by
      apply sub_eq_zero.mp
      rw [payoff_sub_payoff, div_mul_cancel₀ V hC.ne', sub_self, mul_zero, zero_div]
    have hlt_pay : (![q 0, 1 - q 0] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![q 0, 1 - q 0]) <
        (![V / C, 1 - V / C] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![q 0, 1 - q 0]) := by
      apply sub_lt_zero.mp
      rw [payoff_sub_payoff]
      have hsq_eq : (q 0 - V / C) * (V - q 0 * C) / 2 = -C * (q 0 - V / C) ^ 2 / 2 := by
        field_simp [hC.ne']
        ring
      have hsq_pos : 0 < C * (q 0 - V / C) ^ 2 / 2 := by
        have hsq : 0 < (q 0 - V / C) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hq0_ne)
        positivity
      linarith
    exact Or.inr ⟨heq_pay, hlt_pay⟩

/-- **Hawk–Dove with cheap fights** (Maynard Smith 1982, Ch. 2): for `0 < C` and `C ≤ V`, the
strategy `![p, 1 - p]` is an evolutionarily stable state of `payoffMatrix V C`
(`IsESS (payoffMatrix V C) ![p, 1 - p]`) if and only if `p = 1` (pure Hawk).

Source: Maynard Smith (1982), Ch. 2. -/
theorem isESS_iff_of_le (V C : ℝ) (hC : 0 < C) (hCV : C ≤ V) (p : ℝ) :
    IsESS (payoffMatrix V C) ![p, 1 - p] ↔ p = 1 := by
  constructor
  · intro hESS
    obtain ⟨_, hp1⟩ := (isMixed_pair_iff p).mp hESS.1
    by_contra hne
    have hp_lt : p < 1 := lt_of_le_of_ne hp1 hne
    have h1mix : (∀ i : Fin 2, 0 ≤ (![1, 1 - 1] : Fin 2 → ℝ) i) ∧
        ∑ i : Fin 2, (![1, 1 - 1] : Fin 2 → ℝ) i = 1 :=
      (isMixed_pair_iff 1).mpr ⟨by norm_num, le_rfl⟩
    have hnash : (0 : ℝ) ≥ (![1, 1 - 1] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![p, 1 - p]) -
        (![p, 1 - p] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix V C *ᵥ ![p, 1 - p]) :=
      sub_nonpos.mpr (hESS.isNash.2 ![1, 1 - 1] h1mix)
    rw [payoff_sub_payoff] at hnash
    have hVpC : 0 < V - p * C := by
      have hpC : p * C < 1 * C := mul_lt_mul_of_pos_right hp_lt hC
      linarith
    have hpos : 0 < (1 - p) * (V - p * C) / 2 := by
      have : 0 < 1 - p := by linarith
      positivity
    linarith
  · intro hp
    subst hp
    refine ⟨(isMixed_pair_iff 1).mpr ⟨by norm_num, le_rfl⟩, ?_⟩
    intro q hq hqne
    have hq_eq : q = ![q 0, 1 - q 0] := vec_eq_pair hq.2
    rw [hq_eq] at hq hqne ⊢
    obtain ⟨_, hq1⟩ := (isMixed_pair_iff (q 0)).mp hq
    have hq0_ne : q 0 ≠ 1 := (pair_ne_iff (q 0) 1).mp hqne
    have hq0_lt : q 0 < 1 := lt_of_le_of_ne hq1 hq0_ne
    rcases hCV.eq_or_lt with hEq | hLt
    · subst hEq
      right
      have heq_pay : (![q 0, 1 - q 0] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix C C *ᵥ ![1, 1 - 1]) =
          (![1, 1 - 1] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix C C *ᵥ ![1, 1 - 1]) := by
        apply sub_eq_zero.mp
        rw [payoff_sub_payoff]
        ring
      have hlt_pay : (![q 0, 1 - q 0] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix C C *ᵥ ![q 0, 1 - q 0]) <
          (![1, 1 - 1] : Fin 2 → ℝ) ⬝ᵥ (payoffMatrix C C *ᵥ ![q 0, 1 - q 0]) := by
        apply sub_lt_zero.mp
        rw [payoff_sub_payoff]
        have hsq : 0 < C * (1 - q 0) ^ 2 / 2 := by
          have : 0 < (1 - q 0) ^ 2 := sq_pos_of_ne_zero (by linarith)
          positivity
        have hfac : (q 0 - 1) * (C - q 0 * C) / 2 = -(C * (1 - q 0) ^ 2 / 2) := by ring
        linarith
      exact ⟨heq_pay, hlt_pay⟩
    · left
      apply sub_lt_zero.mp
      rw [payoff_sub_payoff]
      have hpos : 0 < (1 - q 0) * (V - C) / 2 := by
        have h1 : 0 < 1 - q 0 := by linarith
        have h2 : 0 < V - C := by linarith
        positivity
      have hneg : (q 0 - 1) * (V - 1 * C) / 2 = -((1 - q 0) * (V - C) / 2) := by ring
      linarith

end Domains.Biology.Ecology.HawkDove
