/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Rewinding
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace WantedExt.Probability.RewindingBoundedAtoms

open Cslib.Crypto.Framework Finset

private lemma winProb_map_and {A : Type*} (p q : PMF A) (f g : A → Bool) :
    winProb (p.bind fun a => q.map fun a' => f a && g a') =
      winProb (p.map f) * winProb (q.map g) := by
  rw [winProb_bind]
  have hterm : ∀ a : A,
      winProb (q.map fun a' => f a && g a') =
        (if f a = true then 1 else 0) * winProb (q.map g) := by
    intro a
    cases hfa : f a with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul]
      have hmap : q.map (fun _ => false) = PMF.pure false := by
        ext b
        cases b <;> simp [PMF.map_apply, PMF.pure_apply, q.tsum_coe]
      rw [hmap, winProb]
      simp [PMF.pure_apply]
    | true =>
      simp only [Bool.true_and, ↓reduceIte, one_mul]
  simp_rw [hterm, ← mul_assoc, tsum_mul_right]
  congr 1
  rw [winProb]
  simp only [PMF.map_apply]
  symm
  rw [ENNReal.tsum_toReal_eq (fun a => by split_ifs <;> simp [PMF.apply_ne_top])]
  refine tsum_congr fun a => ?_
  cases hfa : f a <;> simp

set_option linter.unusedFintypeInType false in
/-- **Rewinding bound for PMF state and answer laws with bounded challenge atoms.** The first stage
samples a shared state from `X`, the challenge has the state-dependent law `C s`, and the second
stage samples an answer from `answer s t`. A run succeeds when `ok s t a` is true. If every atom of
`C s` has mass at most `κ` for each state, the one-run success probability `ε` and the probability
`δ` of two successful runs with distinct challenges satisfy `ε ^ 2 - κ * ε ≤ δ` and
`ε ≤ κ + Real.sqrt δ`. The two runs are independent conditional on the shared state; each samples
its own challenge and a fresh answer conditional on that challenge.

For uniform challenges, `κ = 1 / Fintype.card T` gives `ε ^ 2 - ε / Fintype.card T ≤ δ`.
As in the discrete framework, the state and answer laws are arbitrary `PMF`s; only the
challenge type is required to be finite.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
§19.1, Lemma 19.2 and Exercise 19.5(a), extended to state-dependent challenge laws by the
bounded-atom conditioning argument. The uniform deterministic case is
`Cslib.Crypto.Framework.sq_sub_div_card_le_winProb_rewind`. -/
theorem sq_sub_mul_le_winProb_rewind {S T A : Type*} [Fintype T] [DecidableEq T]
    (X : PMF S) (C : S → PMF T) (answer : S → T → PMF A) (ok : S → T → A → Bool)
    (κ : ℝ) (hκ : ∀ s t, (C s t).toReal ≤ κ) :
    let ε := winProb (X.bind fun s => (C s).bind fun t => (answer s t).map (ok s t))
    let δ := winProb (X.bind fun s => (C s).bind fun t => (C s).bind fun t' =>
      (answer s t).bind fun a => (answer s t').map fun a' =>
        ok s t a && ok s t' a' && decide (t ≠ t'))
    ε ^ 2 - κ * ε ≤ δ ∧ ε ≤ κ + Real.sqrt δ := by
  intro ε δ
  have hκ_nonneg : 0 ≤ κ := by
    obtain ⟨s, _⟩ := X.support_nonempty
    obtain ⟨t, _⟩ := (C s).support_nonempty
    exact le_trans ENNReal.toReal_nonneg (hκ s t)
  set p : S → T → ℝ := fun s t => winProb ((answer s t).map (ok s t))
  set g : S → ℝ := fun s => winProb ((C s).bind fun t => (answer s t).map (ok s t))
  set h : S → ℝ := fun s => winProb ((C s).bind fun t => (C s).bind fun t' =>
    (answer s t).bind fun a => (answer s t').map fun a' =>
      ok s t a && ok s t' a' && decide (t ≠ t'))
  have hp0 : ∀ s t, 0 ≤ p s t := fun s t => winProb_nonneg _
  have hp1 : ∀ s t, p s t ≤ 1 := fun s t => winProb_le_one _
  have hg0 : ∀ s, 0 ≤ g s := fun s => winProb_nonneg _
  have hg1 : ∀ s, g s ≤ 1 := fun s => winProb_le_one _
  have hh0 : ∀ s, 0 ≤ h s := fun s => winProb_nonneg _
  have hh1 : ∀ s, h s ≤ 1 := fun s => winProb_le_one _
  have hg_eq : ∀ s, g s = ∑ t : T, (C s t).toReal * p s t := by
    intro s
    simp only [g, p, winProb_bind, tsum_fintype]
  have hh_ge : ∀ s, g s ^ 2 - κ * g s ≤ h s := by
    intro s
    have hinner : ∀ t t' : T,
        winProb ((answer s t).bind fun a => (answer s t').map fun a' =>
          ok s t a && ok s t' a' && decide (t ≠ t')) =
        if t ≠ t' then p s t * p s t' else 0 := by
      intro t t'
      split_ifs with hne
      · simp only [decide_eq_true hne, Bool.and_true]
        exact winProb_map_and (answer s t) (answer s t') (ok s t) (ok s t')
      · simp only [decide_eq_false hne, Bool.and_false]
        have hmap : (answer s t').map (fun _ => false) = PMF.pure false := by
          ext b
          cases b <;> simp [PMF.map_apply, PMF.pure_apply, (answer s t').tsum_coe]
        have hconst : ((answer s t).bind fun _ => (answer s t').map fun _ => false) =
            PMF.pure false := by
          simp_rw [hmap]
          ext b
          cases b <;> simp [PMF.pure_apply]
        rw [hconst, winProb]
        simp [PMF.pure_apply]
    have hh_eq : h s = ∑ t : T, (C s t).toReal *
        ∑ t' : T, (C s t').toReal * (if t ≠ t' then p s t * p s t' else 0) := by
      dsimp only [h]
      rw [winProb_bind, tsum_fintype]
      refine sum_congr rfl fun t _ => ?_
      congr 1
      rw [winProb_bind, tsum_fintype]
      refine sum_congr rfl fun t' _ => ?_
      rw [hinner]
    have hsq_split : (∑ t : T, (C s t).toReal * p s t) ^ 2 =
        (∑ t : T, (C s t).toReal *
          ∑ t' : T, (C s t').toReal * (if t ≠ t' then p s t * p s t' else 0)) +
        ∑ t : T, ((C s t).toReal * p s t) ^ 2 := by
      rw [sq, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_sum]
      have hite : ((C s t).toReal * p s t) ^ 2 =
          ∑ t' : T, if t = t' then ((C s t).toReal * p s t) ^ 2 else 0 := by
        simp [Finset.sum_ite_eq]
      rw [hite, ← sum_add_distrib]
      refine sum_congr rfl fun t' _ => ?_
      by_cases hteq : t = t'
      · subst hteq; simp; ring
      · simp only [hteq, ↓reduceIte, ne_eq, not_false_eq_true, add_zero]; ring
    have hdiag_le : ∑ t : T, ((C s t).toReal * p s t) ^ 2 ≤ κ * g s := by
      rw [hg_eq s, mul_sum]
      refine sum_le_sum fun t _ => ?_
      have hc0 : 0 ≤ (C s t).toReal := ENNReal.toReal_nonneg
      have hcκ : (C s t).toReal ≤ κ := hκ s t
      have hp0' : 0 ≤ p s t := hp0 s t
      have hp1' : p s t ≤ 1 := hp1 s t
      have hcp_le : (C s t).toReal * p s t ≤ κ := by
        calc (C s t).toReal * p s t ≤ (C s t).toReal * 1 :=
              mul_le_mul_of_nonneg_left hp1' hc0
          _ = (C s t).toReal := mul_one _
          _ ≤ κ := hcκ
      have hcp0 : 0 ≤ (C s t).toReal * p s t := mul_nonneg hc0 hp0'
      calc ((C s t).toReal * p s t) ^ 2
          = ((C s t).toReal * p s t) * ((C s t).toReal * p s t) := sq _
        _ ≤ κ * ((C s t).toReal * p s t) := mul_le_mul_of_nonneg_right hcp_le hcp0
    rw [hh_eq]
    rw [← hg_eq s] at hsq_split
    linarith
  have hw : Summable fun s => (X s).toReal := ENNReal.summable_toReal (by simp [X.tsum_coe])
  have hone : ∑' s, (X s).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun s => X.apply_ne_top s, X.tsum_coe, ENNReal.toReal_one]
  have hs1 : Summable fun s => (X s).toReal * g s :=
    hw.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (hg0 s))
      (fun s => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg1 s))
  have hs2 : Summable fun s => (X s).toReal * g s ^ 2 :=
    hw.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (fun s => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ (hg0 s) (hg1 s)))
  have hsh : Summable fun s => (X s).toReal * h s :=
    hw.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (hh0 s))
      (fun s => mul_le_of_le_one_right ENNReal.toReal_nonneg (hh1 s))
  have hε_eq : ε = ∑' s, (X s).toReal * g s := winProb_bind X _
  have hδ_eq : δ = ∑' s, (X s).toReal * h s := winProb_bind X _
  have hvar : ∑' s, (X s).toReal * (g s - ε) ^ 2 = ∑' s, (X s).toReal * g s ^ 2 - ε ^ 2 := by
    calc ∑' s, (X s).toReal * (g s - ε) ^ 2
        = ∑' s, ((X s).toReal * g s ^ 2 - 2 * ε * ((X s).toReal * g s) +
            ε ^ 2 * (X s).toReal) := tsum_congr fun s => by ring
      _ = ∑' s, (X s).toReal * g s ^ 2 - ε ^ 2 := by
        rw [(hs2.sub (hs1.mul_left _)).tsum_add (hw.mul_left _), hs2.tsum_sub (hs1.mul_left _),
          tsum_mul_left, tsum_mul_left, hone, ← hε_eq]
        ring
  have hvar_nonneg : 0 ≤ ∑' s, (X s).toReal * (g s - ε) ^ 2 :=
    tsum_nonneg fun s => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hbound1 : ε ^ 2 - κ * ε ≤ δ := by
    have hsum_le : ∑' s, (X s).toReal * (g s ^ 2 - κ * g s) ≤ ∑' s, (X s).toReal * h s :=
      Summable.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hh_ge s) ENNReal.toReal_nonneg)
        (by
          have : (fun s => (X s).toReal * (g s ^ 2 - κ * g s)) =
              fun s => (X s).toReal * g s ^ 2 - κ * ((X s).toReal * g s) := by
            ext s; ring
          rw [this]
          exact hs2.sub (hs1.mul_left _))
        hsh
    have hlhs : ∑' s, (X s).toReal * (g s ^ 2 - κ * g s) =
        ∑' s, (X s).toReal * g s ^ 2 - κ * ε := by
      calc ∑' s, (X s).toReal * (g s ^ 2 - κ * g s)
          = ∑' s, ((X s).toReal * g s ^ 2 - κ * ((X s).toReal * g s)) :=
            tsum_congr fun s => by ring
        _ = ∑' s, (X s).toReal * g s ^ 2 - κ * ε := by
          rw [hs2.tsum_sub (hs1.mul_left _), tsum_mul_left, ← hε_eq]
    rw [hδ_eq]
    linarith
  refine ⟨hbound1, ?_⟩
  by_cases hle : ε ≤ κ
  · linarith [Real.sqrt_nonneg δ]
  · push Not at hle
    have hsq : (ε - κ) ^ 2 ≤ δ := by nlinarith
    have hsqrt : ε - κ ≤ Real.sqrt δ := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ ε - κ)]
      exact Real.sqrt_le_sqrt hsq
    linarith

end WantedExt.Probability.RewindingBoundedAtoms
